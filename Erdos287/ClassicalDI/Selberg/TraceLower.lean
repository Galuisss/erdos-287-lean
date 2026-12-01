import Erdos287.ClassicalDI.Selberg.FullPacket
import Erdos287.ClassicalDI.Selberg.TraceEstimates
import Erdos287.ClassicalDI.Selberg.Atoms
import Erdos287.ClassicalDI.Bessel.SourceSign

namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma radial_positive_support {N : ℕ} (hN : 0 < N) (U : ℝ) (n : ℤ) (hn : n≠0) :
    ∀ᵐ e ∂surfaceSpectralMeasure hN (bandRadialCoefficient hN U n hn), e ∈ Ioc 0 U := by
  have hb := surfaceSpectralMeasure_fixed_projection_ae hN (Icc 0 U) measurableSet_Icc _
    (bandRadialCoefficient_projection hN U n hn)
  have hz : ∀ᵐ e ∂surfaceSpectralMeasure hN (bandRadialCoefficient hN U n hn), e≠0 := by
    rw [ae_iff]
    simpa only [not_not,Set.setOf_eq_eq_singleton] using
      TauCetiPort.Smooth.bandRadialCoefficient_zero_spectral_mass hN U n hn
  filter_upwards [hb,hz] with e he hn
  exact ⟨lt_of_le_of_ne he.1 (Ne.symm hn),he.2⟩

lemma source_good_exceptional_nonnegative {Y e : ℝ} (hY : 1 ≤ Y)
    (he : e∈Ico (3/16 : ℝ) (1/4)) :
    0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) e).re := by
  have hlow := he.1
  have hhigh := he.2
  let r := Real.sqrt (1/4-e)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr' : r ≤ 1/4 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num,by nlinarith⟩
  have h := ClassicalDI.Bessel.sourceExceptionalWeight_coercive Y hY hr hr'
  rw [ClassicalDI.Bessel.sourceExceptionalWeight_apply Y hY hr hr'] at h
  rw [sameSignPositiveMultiplier,ite_eq_right (not_le_of_gt hhigh)]
  exact (by positivity : 0 ≤ Y^(2*r)/16).trans h

lemma source_exceptional_nonnegative_of_packet {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {Y : ℝ} (hY : 1 ≤ Y)
    (hpacket : ∀ i : BadIndex hN, 0 < badEigenvalue hN i →
      0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) (badEigenvalue hN i)).re) :
    ∀ᵐ e ∂(surfaceSpectralMeasure hN u).restrict (Ioo 0 (1/4)),
      0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) e).re := by
  have hB := (ae_restrict_iff' measurableSet_Ioo).mp
    (badBand_multiplier_nonnegative_of_packet hN u hY hpacket)
  filter_upwards [ae_restrict_of_ae hB,ae_restrict_mem measurableSet_Ioo] with e he heExc
  by_cases h : e < 3/16
  · exact he ⟨heExc.1,h⟩
  · exact source_good_exceptional_nonnegative hY ⟨le_of_not_gt h,heExc.2⟩

lemma source_atom_quadratic_lower {N : ℕ} (hN : 0 < N) {U Y lam c r : ℝ}
    (hU : 1/4 ≤ U) (hY : 1 ≤ Y) {n : ℕ} (hn : 0 < n) (hlam : lam∈Ioo (0 : ℝ) (3/16))
    (hpacket : ∀ i : BadIndex hN, 0 < badEigenvalue hN i →
      0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) (badEigenvalue hN i)).re)
    (hlower : c*Y^(2*r) ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) lam).re) :
    c*Y^(2*r)*(surfaceSpectralMeasure hN (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne'))).real {lam} ≤
      -(sameSignOrdinaryMaassBandPairing hN U (sourceLogTest Y hY) n n hn hn).re +
        Real.exp 301200*(1+Real.log (2*Y))*derivativeBudget (sourceLogTest Y hY)*(1+(n : ℝ)/N) := by
  let g := sourceLogTest Y hY
  let z := bandRadialCoefficient hN U n (by exact_mod_cast hn.ne')
  let μ := surfaceSpectralMeasure hN z
  let F : ℝ → ℝ := fun e => -(sameSignPositiveMultiplier g e).re
  have hi : Integrable F μ :=
    (bandRadialCoefficient_native_integrable hN (by linarith) g hY _ (by exact_mod_cast hn.ne')).re.neg
  have hexc := source_exceptional_nonnegative_of_packet hN z hY hpacket
  have hsub : ({lam} : Set ℝ) ⊆ Ioo 0 (1/4) := by
    intro e he
    rw [mem_singleton_iff.mp he]
    exact ⟨hlam.1,by linarith [hlam.2]⟩
  have hAtom : c*Y^(2*r)*μ.real {lam} ≤ ∫ e in Ioo (0 : ℝ) (1/4), F e ∂μ := by
    calc
      _ ≤ F lam*μ.real {lam} := mul_le_mul_of_nonneg_right hlower measureReal_nonneg
      _ = ∫ e in ({lam} : Set ℝ), F e ∂μ := by
        rw [integral_singleton]
        simp only [Measure.real,smul_eq_mul]
        ring
      _ ≤ _ := setIntegral_mono_set hi.integrableOn hexc (Filter.Eventually.of_forall (fun _ he => hsub he))
  have hpartition : (∫ e, F e ∂μ) =
      (∫ e in Ioo (0 : ℝ) (1/4), F e ∂μ)+(∫ e in Icc (1/4 : ℝ) U, F e ∂μ) := by
    have hdisj : Disjoint (Ioo (0 : ℝ) (1/4)) (Icc (1/4 : ℝ) U) := by
      apply disjoint_left.mpr
      intro e he hR
      exact (not_le_of_gt he.2) hR.1
    have hunion : Ioo (0 : ℝ) (1/4) ∪ Icc (1/4 : ℝ) U = Ioc 0 U := by
      ext e
      constructor
      · rintro (he|he)
        · exact ⟨he.1,he.2.le.trans hU⟩
        · exact ⟨by linarith [he.1],he.2⟩
      · intro he
        by_cases h : e < 1/4
        · exact Or.inl ⟨he.1,h⟩
        · exact Or.inr ⟨le_of_not_gt h,he.2⟩
    rw [← setIntegral_union hdisj measurableSet_Icc hi.integrableOn hi.integrableOn,hunion]
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [radial_positive_support hN U (n : ℤ) (by exact_mod_cast hn.ne')] with e he
    exact (indicator_of_mem he F).symm
  have hR := native_regular_integral_abs_bound hN (U:=U) (by linarith) g hY hn
  have hR' : -(∫ e in Icc (1/4 : ℝ) U, F e ∂μ) ≤
      Real.exp 301200*(1+Real.log (2*Y))*derivativeBudget g*(1+(n : ℝ)/N) := by
    rw [show (∫ e in Icc (1/4 : ℝ) U, F e ∂μ) =
      -(∫ e in Icc (1/4 : ℝ) U, (sameSignPositiveMultiplier g e).re ∂μ) from integral_neg _]
    have h := le_abs_self (∫ e in Icc (1/4 : ℝ) U, (sameSignPositiveMultiplier g e).re ∂μ)
    simpa only [neg_neg] using h.trans hR
  rw [sameSignOrdinaryMaassBandPairing_re]
  have htotal : -(∫ e, (sameSignPositiveMultiplier g e).re ∂μ) = ∫ e, F e ∂μ := (integral_neg _).symm
  change c*Y^(2*r)*μ.real {lam} ≤ -(∫ e, (sameSignPositiveMultiplier g e).re ∂μ)+_
  rw [htotal,hpartition]
  linarith

end
end Erdos287.ClassicalDI.Selberg
