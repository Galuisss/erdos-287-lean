module

public import Erdos287.HolomorphicPoincare.Holomorphic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.NumberTheory.ModularForms.Identities

/-! Decay of positive-frequency holomorphic Poincaré summands at rational cusps. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Filter Set Matrix EisensteinSeries
open scoped MatrixGroups ModularForm Topology

lemma seed_isZeroAtImInfty {n : ℕ} (hn : 0 < n) : IsZeroAtImInfty (seed n) := by
  rw [IsZeroAtImInfty, ZeroAtFilter, tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_seed]
  have hc : (0 : ℝ) < 2 * Real.pi * n := by positivity
  simpa only [neg_mul, Function.comp_def, atImInfty] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_comap.const_mul_atTop hc)

lemma denom_norm_tendsto_atTop (g : SL(2, ℤ)) (hc : g 1 0 ≠ 0) :
    Tendsto (fun z : UpperHalfPlane => ‖denom g z‖) atImInfty atTop := by
  have hh : Tendsto (fun z : UpperHalfPlane => |(g 1 0 : ℝ)| * z.im) atImInfty atTop :=
    tendsto_comap.const_mul_atTop (abs_pos.mpr (by exact_mod_cast hc))
  apply tendsto_atTop_mono _ hh
  intro z
  have he : |(denom g z).im| = |(g 1 0 : ℝ)| * z.im := by
    rw [ModularGroup.denom_apply]
    simp [Complex.mul_im, abs_mul, abs_of_pos z.im_pos]
  rw [← he]
  exact Complex.abs_im_le_norm _

lemma slash_seed_isZeroAtImInfty {w n : ℕ} (hw : 0 < w) (hn : 0 < n) (g : SL(2, ℤ)) :
    IsZeroAtImInfty (seed n ∣[((2 * w : ℕ) : ℤ)] g) := by
  by_cases hc : g 1 0 = 0
  · exact (seed_isZeroAtImInfty hn).slash _ (by change ((g 1 0 : ℤ) : ℝ) = 0; exact_mod_cast hc)
  rw [IsZeroAtImInfty, ZeroAtFilter, tendsto_zero_iff_norm_tendsto_zero]
  have hh := tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop (by omega : 2 * w ≠ 0)).comp (denom_norm_tendsto_atTop g hc))
  apply squeeze_zero (fun _ => norm_nonneg _) _ hh
  intro z
  simp only [ModularForm.SL_slash_apply, zpow_neg, zpow_natCast, norm_mul, norm_inv, norm_pow]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
    (norm_seed_le_one n _)

/-- The canonical representative has the exact positive primitive bottom row. -/
def matrix {N : ℕ} (q : CuspCoset N) : CongruenceSubgroup.Gamma0 N :=
  matrixOfRow (primitiveRowEquiv N q)

lemma matrix_bottomRow {N : ℕ} (q : CuspCoset N) :
    CuspMultiplicity.modularBottomRow (matrix q).val = row q :=
  matrixOfRow_bottomRow _

lemma term_eq_slash_matrix {N : ℕ} (w n : ℕ) (q : CuspCoset N) :
    term w n q = seed n ∣[((2 * w : ℕ) : ℤ)] (matrix q).val := by
  have he : mkCoset (matrix q) = q := (primitiveRowEquiv N).left_inv q
  calc
    _ = term w n (mkCoset (matrix q)) := congrArg (term w n) he.symm
    _ = _ := rfl

/-- Actual bottom rows after translation to any rational cusp. -/
def translatedRowVector {N : ℕ} (a : SL(2, ℤ)) (q : CuspCoset N) : Fin 2 → ℤ :=
  rowVector q ᵥ* a.val

lemma translatedRowVector_injective {N : ℕ} (a : SL(2, ℤ)) :
    Function.Injective (translatedRowVector (N := N) a) := by
  intro q r he
  apply rowVector_injective
  have hh := congrArg (fun v => v ᵥ* a⁻¹.val) he
  simpa only [translatedRowVector, vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul,
    mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, vecMul_one] using hh

lemma translatedRowVector_eq {N : ℕ} (a : SL(2, ℤ)) (q : CuspCoset N) :
    translatedRowVector a q = fun j => ((matrix q).val * a) 1 j := by
  have hf := congrArg Prod.fst (matrix_bottomRow q)
  have hs := congrArg Prod.snd (matrix_bottomRow q)
  funext j
  simp only [translatedRowVector, rowVector, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply]
  change (row q).1 * a 0 j + (row q).2 * a 1 j = _
  change (matrix q).val 1 0 = (row q).1 at hf
  change (matrix q).val 1 1 = (row q).2 at hs
  rw [← hf, ← hs]

lemma norm_term_slash_le_eisSummand {N : ℕ} (w n : ℕ) (a : SL(2, ℤ))
    (q : CuspCoset N) (z : UpperHalfPlane) :
    ‖(term w n q ∣[((2 * w : ℕ) : ℤ)] a) z‖ ≤
      ‖eisSummand (2 * w : ℕ) (translatedRowVector a q) z‖ := by
  rw [term_eq_slash_matrix, ← SlashAction.slash_mul, translatedRowVector_eq]
  simp only [ModularForm.SL_slash_apply, eisSummand, zpow_neg, zpow_natCast, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_seed_le_one n _)

end

end Erdos287.HolomorphicPoincare
