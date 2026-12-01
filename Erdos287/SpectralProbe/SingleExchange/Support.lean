import Erdos287.SpectralProbe.QuarterAtomPairing
import Erdos287.TauCetiPort.Smooth.ZeroEigenvalue.RadialAtoms

/-! The remaining spectral-gap input is stated on the original surface PVM and radial columns. -/

namespace Erdos287.SpectralProbe.SingleExchange

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution TauCetiPort.Smooth
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

def lowerExceptionalEdge : ℝ := 1 / 4 - (7 / 64 : ℝ) ^ 2

lemma lowerExceptionalEdge_pos : 0 < lowerExceptionalEdge := by norm_num [lowerExceptionalEdge]

def RadialGap {N : ℕ} (hN : 0 < N) (U : ℝ) (I : Finset ℤ)
    (hn0 : ∀ n ∈ I, n ≠ 0) : Prop :=
  ∀ n (hnI : n ∈ I), surfaceSpectralProjection hN (Ioo 0 lowerExceptionalEdge) measurableSet_Ioo
    (bandRadialCoefficient hN U n (hn0 n hnI)) = 0

lemma projection_bandCoefficientVector_zero {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (B : Set ℝ) (hB : MeasurableSet B)
    (hzero : ∀ n (hnI : n ∈ I), surfaceSpectralProjection hN B hB (bandRadialCoefficient hN U n (hn0 n hnI)) = 0) :
    surfaceSpectralProjection hN B hB (bandCoefficientVector hN U I a hn0) = 0 := by
  simp only [bandCoefficientVector, map_sum, map_smul]
  apply Finset.sum_eq_zero
  intro n hn
  rw [hzero n n.property, smul_zero]

lemma bandCoefficientVector_zero_atom {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    surfaceSpectralProjection hN {0} (measurableSet_singleton _) (bandCoefficientVector hN U I a hn0) = 0 :=
  projection_bandCoefficientVector_zero hN U I a hn0 _ _
    (fun n hn => zero_projection_bandRadialCoefficient hN U n (hn0 n hn))

lemma surfaceMeasure_null_of_projection_zero {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (B : Set ℝ) (hB : MeasurableSet B)
    (hu : surfaceSpectralProjection hN B hB u = 0) : surfaceSpectralMeasure hN u B = 0 := by
  have hh := surfaceSpectralProjection_inner hN B hB u
  rw [hu, inner_zero_right] at hh
  have hr : (surfaceSpectralMeasure hN u).real B = 0 := Complex.ofReal_injective hh.symm
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hr

theorem bandCoefficientVector_surface_support {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hgap : RadialGap hN U I hn0) :
    ∀ᵐ e ∂surfaceSpectralMeasure hN (bandCoefficientVector hN U I a hn0), e ∈ Icc lowerExceptionalEdge U := by
  let z := bandCoefficientVector hN U I a hn0
  have hzero : ∀ᵐ e ∂surfaceSpectralMeasure hN z, e ∉ ({0} : Set ℝ) := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using surfaceMeasure_null_of_projection_zero hN z {0} (measurableSet_singleton _)
      (bandCoefficientVector_zero_atom hN U I a hn0)
  have hbad : ∀ᵐ e ∂surfaceSpectralMeasure hN z, e ∉ Ioo 0 lowerExceptionalEdge := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using surfaceMeasure_null_of_projection_zero hN z _ measurableSet_Ioo
      (projection_bandCoefficientVector_zero hN U I a hn0 _ _ hgap)
  have hband := surfaceSpectralMeasure_fixed_projection_ae hN (Icc 0 U) measurableSet_Icc z
    (bandCoefficientVector_projection hN U I a hn0)
  filter_upwards [hzero, hbad, hband] with e he hgap heU
  have he0 : e ≠ 0 := by simpa only [mem_singleton_iff] using he
  have hep : 0 < e := lt_of_le_of_ne heU.1 (Ne.symm he0)
  exact ⟨le_of_not_gt (fun h => hgap ⟨hep, h⟩), heU.2⟩

theorem bandCoefficientVector_scalar_support {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hgap : RadialGap hN U I hn0) :
    ∀ᵐ e : spectrum ℝ (bandLaplacian hN U) ∂scalarMeasure (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0),
        (e : ℝ) ∈ Icc lowerExceptionalEdge U := by
  have hs : ∀ᵐ e ∂realScalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (bandCoefficientVector hN U I a hn0), e ∈ Icc lowerExceptionalEdge U := by
    have he : realScalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (bandCoefficientVector hN U I a hn0) = surfaceSpectralMeasure hN (bandCoefficientVector hN U I a hn0) :=
      surface_band_realScalarMeasure hN U _ (bandCoefficientVector_projection hN U I a hn0)
        (bandLaplacian_isSelfAdjoint hN U)
    rw [he]
    exact bandCoefficientVector_surface_support hN U I a hn0 hgap
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable hs

end
end Erdos287.SpectralProbe.SingleExchange
