module

public import Erdos287.HolomorphicPoincare.MixedSeries

/-! Absolute horizontal Fourier expansion after any genuine real cusp normalization. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare EisensteinSeries
open scoped MatrixGroups ModularForm

set_option backward.isDefEq.respectTransparency false

def realSlashFactor (k : ℤ) (A : SL(2, ℝ)) (z : UpperHalfPlane) : ℂ :=
  ((A 1 0 : ℂ) * (z : ℂ) + (A 1 1 : ℂ)) ^ (-k)

lemma realSlashFactor_continuous (k : ℤ) (A : SL(2, ℝ)) : Continuous (realSlashFactor k A) := by
  have hd : Continuous (fun z : UpperHalfPlane => (A 1 0 : ℂ) * (z : ℂ) + (A 1 1 : ℂ)) := by fun_prop
  apply hd.zpow₀
  intro z
  left
  exact denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ A) z

lemma continuous_slash_term {N : ℕ} (k n : ℕ) (q : CuspCoset N) (A : SL(2, ℝ)) :
    Continuous (term k n q ∣[((2 * k : ℕ) : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ A) := by
  change Continuous (fun z => (term k n q ∣[((2 * k : ℕ) : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ A) z)
  simp only [real_slash_apply]
  exact (((term_mdifferentiable k n q).continuous).comp (continuous_const_smul A)).mul
    (realSlashFactor_continuous _ A)

lemma summable_integral_norm_slashFourierTerm {N k : ℕ} (hk : 2 ≤ k) (n : ℕ) (m : ℤ)
    (A : SL(2, ℝ)) {y : ℝ} (hy : 0 < y) :
    Summable (fun q : CuspCoset N => ∫ x in Ioc (0 : ℝ) 1,
      ‖(term k n q ∣[((2 * k : ℕ) : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ A)
        (horocyclePoint x y hy) * phase (-m) x‖) := by
  let p := fun x => A • horocyclePoint x y hy
  have hp : Continuous p := (continuous_const_smul A).comp (horocyclePoint_continuous hy)
  have hK : IsCompact (p '' Icc (0 : ℝ) 1) := isCompact_Icc.image hp
  obtain ⟨a, b, hb, hKb⟩ := subset_verticalStrip_of_isCompact hK
  let H := fun x => realSlashFactor ((2 * k : ℕ) : ℤ) A (horocyclePoint x y hy)
  have hH : Continuous H := (realSlashFactor_continuous _ A).comp (horocyclePoint_continuous hy)
  obtain ⟨T, hT⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hH.continuousOn
  have hT0 : 0 ≤ T := (norm_nonneg (H 0)).trans (hT 0 (by norm_num))
  let bound : CuspCoset N → ℝ := fun q =>
    T * (r ⟨⟨a, b⟩, hb⟩ ^ (-(2 * k : ℕ) : ℝ) * ‖rowVector q‖ ^ (-(2 * k : ℕ) : ℝ))
  have hkR : (2 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 2 < 2 * k)
  have hs : Summable bound :=
    (((summable_one_div_norm_rpow hkR).comp_injective (rowVector_injective (N := N))).mul_left _).mul_left T
  apply hs.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
  intro q
  have hc : Continuous (fun x =>
      (term k n q ∣[((2 * k : ℕ) : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ A)
        (horocyclePoint x y hy) * phase (-m) x) :=
    ((continuous_slash_term k n q A).comp (horocyclePoint_continuous hy)).mul (phase_continuous _)
  calc
    _ ≤ ∫ x in Ioc (0 : ℝ) 1, bound q := by
      apply setIntegral_mono_on hc.norm.integrableOn_Ioc (integrable_const _) measurableSet_Ioc
      intro x hx
      rw [real_slash_apply, norm_mul, norm_mul, norm_phase, mul_one]
      have ht := norm_term_le_verticalStrip (N := N) k n q hb
        (hKb ⟨x, Ioc_subset_Icc_self hx, rfl⟩)
      have hh := hT x (Ioc_subset_Icc_self hx)
      exact (mul_le_mul ht hh (norm_nonneg _) ((norm_nonneg _).trans ht)).trans_eq (mul_comm _ _)
    _ = _ := by simp

theorem fourierCoefficient_series_slash {N k : ℕ} (hk : 2 ≤ k) (n : ℕ) (m : ℤ)
    (A : SL(2, ℝ)) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (series N k n ∣[((2 * k : ℕ) : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ A) m hy =
      ∑' q : CuspCoset N, fourierCoefficient
        (term k n q ∣[((2 * k : ℕ) : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ A) m hy := by
  have hint (q : CuspCoset N) : IntegrableOn (fun x =>
      (term k n q ∣[((2 * k : ℕ) : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ A)
        (horocyclePoint x y hy) * phase (-m) x) (Ioc (0 : ℝ) 1) :=
    (((continuous_slash_term k n q A).comp (horocyclePoint_continuous hy)).mul
      (phase_continuous _)).integrableOn_Ioc
  simp only [fourierCoefficient, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc
    _ = ∫ x in Ioc (0 : ℝ) 1, ∑' q : CuspCoset N,
        (term k n q ∣[((2 * k : ℕ) : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ A)
          (horocyclePoint x y hy) * phase (-m) x := by
      congr 1
      funext x
      simp only [real_slash_apply, series, ← tsum_mul_right]
    _ = _ := (integral_tsum_of_summable_integral_norm hint
      (summable_integral_norm_slashFourierTerm hk n m A hy)).symm

theorem summable_fourierCoefficient_slash_term {N k : ℕ} (hk : 2 ≤ k) (n : ℕ) (m : ℤ)
    (A : SL(2, ℝ)) {y : ℝ} (hy : 0 < y) :
    Summable (fun q : CuspCoset N => fourierCoefficient
      (term k n q ∣[((2 * k : ℕ) : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ A) m hy) := by
  apply Summable.of_norm
  apply (summable_integral_norm_slashFourierTerm hk n m A hy).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro q
  rw [fourierCoefficient, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact norm_integral_le_integral_norm _

end
end Erdos287.HolomorphicPoincare
