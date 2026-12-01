module

public import Erdos287.TauCetiPort.Smooth.ZeroEigenvalue.HorizontalBudget
public import Erdos287.SpectralProbe.Pairing
public import Erdos287.SpectralGap.StripMean

@[expose] public section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare SpectralGap PoincareBound
open scoped ComplexConjugate

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma heightTest_memLp {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b) :
    MemLp (fun y : ℝ => (1 / y ^ 2 : ℝ) • φ y) 2 (volume.restrict (Icc b B)) := by
  have hm : Measurable (fun y : ℝ => (1 / y ^ 2 : ℝ) • φ y) :=
    (measurable_const.div (measurable_id.pow_const 2)).smul hφ.measurable
  have hc : ContinuousOn (fun y : ℝ => (1 / y ^ 2 : ℝ) • φ y) (Icc b B) :=
    (continuousOn_const.div (continuousOn_id.pow 2)
      (fun y hy => pow_ne_zero _ (hb.trans_le hy.1).ne')).smul hφ.continuousOn
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    ((hc.norm.pow 2).integrableOn_compact isCompact_Icc)

/-- A fixed nonzero compact-height Poincaré test is controlled by genuine Dirichlet energy. -/
theorem exists_poincare_pairing_energy_bound {N : ℕ} (hN : 0 < N) {n : ℤ} (hn : n ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : smoothL2Domain N)
      (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N)),
      ‖inner ℂ (smoothL2Embedding N F) (poincareL2 hN n hφ hb hcut)‖ ^ 2 ≤
        C * ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  let ht := heightTest_memLp hφ (B := B) hb
  let T := ht.toLp (fun y : ℝ => (1 / y ^ 2 : ℝ) • φ y)
  let M : ℝ := 1 + Real.pi / ((N : ℝ) * b)
  refine ⟨M * ‖T‖ ^ 2, by dsimp [M]; positivity, fun F hE => ?_⟩
  have hc : MemLp (heightFourierCoefficient F.val n) 2 (volume.restrict (Icc b B)) := by
    apply (memLp_two_iff_integrable_sq_norm
      (heightFourierCoefficient_measurable F.property.2.1.continuous.measurable n).aestronglyMeasurable).mpr
    exact ((heightCoefficient_interval_continuous F.property.2.1 n hb).norm.pow 2).integrableOn_compact isCompact_Icc
  let f := hc.toLp (heightFourierCoefficient F.val n)
  have hpair : inner ℂ (smoothL2Embedding N F) (poincareL2 hN n hφ hb hcut) = inner ℂ f T := by
    change inner ℂ (SpectralProbe.continuousSurfaceVector F.property.2.1.continuous F.property.1 F.property.2.2)
      (poincareL2 hN n hφ hb hcut) = _
    rw [SpectralProbe.continuousSurfaceVector_inner_poincare hN F.property.2.1.continuous
      F.property.1 F.property.2.2 n hφ hb hcut]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Icc b B ⊆ Ioi (0 : ℝ) from fun _ hy => hb.trans_le hy.1)
      (fun y hy => by
        have hz : φ y = 0 := by
          by_contra hh
          exact hy.2 (hcut y hh)
        simp only [hz, zero_mul, smul_zero])]
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hc.coeFn_toLp, ht.coeFn_toLp] with y hfy hTy
    change f y = heightFourierCoefficient F.val n y at hfy
    change T y = (1 / y ^ 2 : ℝ) • φ y at hTy
    rw [RCLike.inner_apply, hfy, hTy]
    simp only [Complex.real_smul]
    ring
  have hf : ‖f‖ ^ 2 ≤ M * ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
    rw [l2_norm_sq_eq_integral]
    have he := smooth_nonzero_fourier_height_energy_bound hN F hE hn hb hbB
    apply le_trans (le_of_eq ?_) he
    apply integral_congr_ae
    filter_upwards [hc.coeFn_toLp] with y hy
    rw [hy]
  rw [hpair]
  have hCS := pow_le_pow_left₀ (norm_nonneg (inner ℂ f T)) (norm_inner_le_norm (𝕜 := ℂ) f T) 2
  rw [mul_pow] at hCS
  exact hCS.trans ((mul_le_mul_of_nonneg_right hf (sq_nonneg ‖T‖)).trans_eq (by ring))

end

end Erdos287.TauCetiPort.Smooth
