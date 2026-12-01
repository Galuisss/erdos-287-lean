module

public import Erdos287.HolomorphicPoincare.Basic
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.IsBoundedAtImInfty
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.UniformConvergence

/-! Absolute and locally uniform convergence of the genuine holomorphic cusp-coset sum. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare EisensteinSeries Set
open scoped MatrixGroups ModularForm

/-- The actual primitive row, written as the vector indexing the Eisenstein majorant. -/
def rowVector {N : ℕ} (q : CuspCoset N) : Fin 2 → ℤ := ![(row q).1, (row q).2]

lemma rowVector_injective {N : ℕ} : Function.Injective (rowVector (N := N)) := by
  intro q r he
  apply row_injective
  exact Prod.ext (congrFun he 0) (congrFun he 1)

lemma norm_term_le_eisSummand {N : ℕ} (w n : ℕ) (q : CuspCoset N) (z : UpperHalfPlane) :
    ‖term w n q z‖ ≤ ‖eisSummand (2 * w : ℕ) (rowVector q) z‖ := by
  induction q using Quotient.inductionOn with | h g =>
    change ‖(seed n ∣[((2 * w : ℕ) : ℤ)] g.val) z‖ ≤ _
    simp only [ModularForm.SL_slash_apply, zpow_neg, zpow_natCast]
    rw [denom_even_pow_eq_cosetRow]
    simp only [eisSummand, rowVector, row_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      zpow_neg, zpow_natCast, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_seed_le_one n _)

/-- Absolute convergence for every level, all nonnegative frequencies and even weight at least four. -/
theorem summable_norm_term {N w : ℕ} (hw : 2 ≤ w) (n : ℕ) (z : UpperHalfPlane) :
    Summable (fun q : CuspCoset N => ‖term w n q z‖) := by
  have hk : (3 : ℤ) ≤ (2 * w : ℕ) := by omega
  have hh := (summable_norm_eisSummand hk z).comp_injective (rowVector_injective (N := N))
  exact hh.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => norm_term_le_eisSummand w n q z)

theorem summable_term {N w : ℕ} (hw : 2 ≤ w) (n : ℕ) (z : UpperHalfPlane) :
    Summable (fun q : CuspCoset N => term w n q z) :=
  (summable_norm_term hw n z).of_norm

lemma norm_term_le_verticalStrip {N : ℕ} (w n : ℕ) (q : CuspCoset N)
    {A B : ℝ} (hB : 0 < B) {z : UpperHalfPlane} (hz : z ∈ verticalStrip A B) :
    ‖term w n q z‖ ≤
      r ⟨⟨A, B⟩, hB⟩ ^ (-(2 * w : ℕ) : ℝ) * ‖rowVector q‖ ^ (-(2 * w : ℕ) : ℝ) := by
  apply (norm_term_le_eisSummand w n q z).trans
  simpa only [eisSummand, norm_zpow, ← Real.rpow_intCast, Int.cast_neg,
    Int.cast_natCast] using
      summand_bound_of_mem_verticalStrip (by positivity : (0 : ℝ) ≤ (2 * w : ℕ))
        (rowVector q) hB hz

/-- Local uniform convergence follows from the same two-dimensional Eisenstein majorant. -/
theorem series_tendstoLocallyUniformly {N w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    TendstoLocallyUniformly
      (fun s : Finset (CuspCoset N) => fun z => ∑ q ∈ s, term w n q z)
      (series N w n) Filter.atTop := by
  have hk : (2 : ℝ) < (2 * w : ℕ) := by exact_mod_cast (by omega : 2 < 2 * w)
  have hs : Summable (fun q : CuspCoset N => ‖rowVector q‖ ^ (-(2 * w : ℕ) : ℝ)) := by
    exact (summable_one_div_norm_rpow hk).comp_injective rowVector_injective
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, B, hB, hKAB⟩ := subset_verticalStrip_of_isCompact hK
  exact (tendstoUniformlyOn_tsum
    (hu := hs.mul_left (r ⟨⟨A, B⟩, hB⟩ ^ (-(2 * w : ℕ) : ℝ)))
    (fun q z hz => norm_term_le_verticalStrip w n q hB hz)).mono hKAB

end

end Erdos287.HolomorphicPoincare
