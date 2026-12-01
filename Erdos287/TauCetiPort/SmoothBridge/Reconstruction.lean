module

public import Erdos287.TauCetiPort.SmoothBridge.FourierSlices
public import Erdos287.MaassPoincare.FullSupport

@[expose] public section

namespace Erdos287.TauCetiPort.SmoothBridge

open MeasureTheory Set MaassPoincare
open scoped Pointwise

noncomputable section

/-- Fubini and the actual hyperbolic density transfer slice equality to cusp-strip equality. -/
theorem ae_eq_standardStrip_of_horocycle_ae {F G : UpperHalfPlane → ℂ}
    (hF : Measurable F) (hG : Measurable G)
    (he : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩)) =ᵐ[
        volume.restrict (Ico (0 : ℝ) 1)]
      (fun x : ℝ => G (UpperHalfPlane.ofComplex ⟨x, y⟩))) :
    F =ᵐ[volume.restrict standardStrip] G := by
  let c : ℝ × ℝ → UpperHalfPlane := fun p => UpperHalfPlane.ofComplex ⟨p.1, p.2⟩
  have hcm : Measurable c := measurable_ofComplex_chart.comp
    Complex.measurableEquivRealProd.symm.measurable
  have hpred : MeasurableSet {p : ℝ × ℝ | F (c p) = G (c p)} :=
    measurableSet_eq_fun (hF.comp hcm) (hG.comp hcm)
  have hp : (fun p => F (c p)) =ᵐ[
      (volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))]
      (fun p => G (c p)) :=
    (Measure.ae_prod_iff_ae_ae hpred).mpr ((Measure.ae_ae_comm hpred).mpr he)
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hp
  have hc := (Complex.volume_preserving_equiv_real_prod.restrict_preimage
    (measurableSet_Ico.prod measurableSet_Ioi)).quasiMeasurePreserving.ae hp
  rw [← coe_standardStrip] at hc
  have hb := (coe_restrict_base_measurePreserving standardStrip).quasiMeasurePreserving.ae hc
  have hb' : F =ᵐ[(volume.comap UpperHalfPlane.coe).restrict standardStrip] G := by
    filter_upwards [hb] with z hz
    change F (UpperHalfPlane.ofComplex
      (Complex.measurableEquivRealProd.symm (Complex.measurableEquivRealProd z))) =
      G (UpperHalfPlane.ofComplex
      (Complex.measurableEquivRealProd.symm (Complex.measurableEquivRealProd z))) at hz
    simpa only [MeasurableEquiv.symm_apply_apply, UpperHalfPlane.ofComplex_apply] using hz
  have habs : (volume : Measure UpperHalfPlane) ≪ volume.comap UpperHalfPlane.coe := by
    rw [UpperHalfPlane.volume_def]
    exact withDensity_absolutelyContinuous _ _
  exact (habs.restrict standardStrip).ae_eq hb'

/-- Integer periodicity extends a genuine standard-strip a.e. equality to the full plane. -/
theorem ae_eq_of_standardStrip_of_periodic {N : ℕ} {F : UpperHalfPlane → ℂ}
    (hF : Measurable F) (u : Lp ℂ 2 (quotientArea N))
    (hper : ∀ (k : ℤ) z, F ((k : ℝ) +ᵥ z) = F z)
    (he : F =ᵐ[volume.restrict standardStrip] surfaceL2Lift u) :
    F =ᵐ[volume] surfaceL2Lift u := by
  let T : Set UpperHalfPlane := {z | F z ≠ surfaceL2Lift u z}
  have hTm : MeasurableSet T :=
    (measurableSet_eq_fun hF (surfaceL2Lift_measurable u)).compl
  have hTD : volume (T ∩ standardStrip) = 0 := by
    have hh : (volume.restrict standardStrip) T = 0 := ae_iff.mp he
    rwa [Measure.restrict_apply hTm] at hh
  have hTi (h : effectiveInfinity N) : h • T = T := by
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change (F (h⁻¹ • z) ≠ surfaceL2Lift u (h⁻¹ • z)) ↔
      (F z ≠ surfaceL2Lift u z)
    obtain ⟨l, hl⟩ := effectiveInfinity_exists_translation h⁻¹
    have hraw : surfaceL2Lift u (h⁻¹ • z) = surfaceL2Lift u z :=
      surfaceL2Lift_invariant u (h⁻¹).val z
    rw [hraw, hl, hper]
  exact ae_iff.mpr
    ((isFundamentalDomain_standardStrip N).measure_zero_of_invariant T hTi hTD)

/-- A continuous periodic representative with the genuine height coefficients represents the
actual quotient vector almost everywhere on the entire upper half-plane. -/
theorem ae_eq_surfaceL2Lift_of_fourier {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {F : UpperHalfPlane → ℂ}
    (hF : Continuous F)
    (hper : ∀ (k : ℤ) z, F ((k : ℝ) +ᵥ z) = F z)
    (hcoeff : ∀ n : ℤ, ∀ᵐ y : ℝ, 0 < y →
      heightFourierCoefficient (surfaceL2Lift u) n y = heightFourierCoefficient F n y) :
    F =ᵐ[volume] surfaceL2Lift u := by
  apply ae_eq_of_standardStrip_of_periodic hF.measurable u hper
  apply ae_eq_standardStrip_of_horocycle_ae hF.measurable (surfaceL2Lift_measurable u)
  have hc : ∀ᵐ y : ℝ, ∀ n : ℤ, 0 < y →
      heightFourierCoefficient (surfaceL2Lift u) n y = heightFourierCoefficient F n y :=
    ae_all_iff.mpr hcoeff
  filter_upwards [surfaceL2Lift_horocycle_memLp_ae hN u, ae_restrict_of_ae hc,
    ae_restrict_mem measurableSet_Ioi] with y hy hcy hypos
  apply ae_eq_of_fourierCoeffOn_eq (continuous_horocycle_memLp hF hypos) hy
  intro n
  rw [← heightFourierCoefficient_eq_fourierCoeffOn,
    ← heightFourierCoefficient_eq_fourierCoeffOn]
  exact (hcy n hypos).symm

/-- Exact congruence invariance of the measurable lift upgrades to pointwise invariance of every
continuous representative in its full upper-half-plane a.e. class. -/
theorem invariant_of_continuous_ae_surfaceL2Lift {N : ℕ}
    (u : Lp ℂ 2 (quotientArea N)) {F : UpperHalfPlane → ℂ}
    (hF : Continuous F) (he : F =ᵐ[volume] surfaceL2Lift u) :
    ∀ (g : effectiveGamma0 N) z, F (g • z) = F z := by
  intro g
  have hcomp := (effective_measurePreserving (g : effectiveModular)).quasiMeasurePreserving.ae he
  have hae : (fun z => F (g • z)) =ᵐ[volume] F := by
    filter_upwards [hcomp, he] with z hgz hz
    exact hgz.trans ((surfaceL2Lift_invariant u g z).trans hz.symm)
  exact congrFun (Measure.eq_of_ae_eq hae (hF.comp (continuous_const_smul g)) hF)

/-- The same pointwise invariance expressed using the original integer congruence group. -/
theorem gamma0_invariant_of_continuous_ae_surfaceL2Lift {N : ℕ}
    (u : Lp ℂ 2 (quotientArea N)) {F : UpperHalfPlane → ℂ}
    (hF : Continuous F) (he : F =ᵐ[volume] surfaceL2Lift u) :
    ∀ (g : CongruenceSubgroup.Gamma0 N) z, F (g.val • z) = F z := by
  intro g z
  simpa only [gammaEffectiveProjection_smul] using
    invariant_of_continuous_ae_surfaceL2Lift u hF he (gammaEffectiveProjection N g) z

/-- The Fourier reconstruction bridge supplies both the true a.e. class and pointwise automorphy. -/
theorem ae_eq_and_invariant_of_fourier {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {F : UpperHalfPlane → ℂ}
    (hF : Continuous F)
    (hper : ∀ (k : ℤ) z, F ((k : ℝ) +ᵥ z) = F z)
    (hcoeff : ∀ n : ℤ, ∀ᵐ y : ℝ, 0 < y →
      heightFourierCoefficient (surfaceL2Lift u) n y = heightFourierCoefficient F n y) :
    (F =ᵐ[volume] surfaceL2Lift u) ∧
      ∀ (g : effectiveGamma0 N) z, F (g • z) = F z := by
  have he := ae_eq_surfaceL2Lift_of_fourier hN u hF hper hcoeff
  exact ⟨he, invariant_of_continuous_ae_surfaceL2Lift u hF he⟩

end

end Erdos287.TauCetiPort.SmoothBridge
