import Erdos287.HolomorphicPoincare.WeightedCompletion
import Erdos287.HolomorphicPoincare.Sampling

/-! Uniform arithmetic control of complete reciprocal-weighted line periodization. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Finset

def reciprocalBlock (q : ℕ) [NeZero q] (n : ℤ) (f : ℝ → ℂ) (x : ℝ) (k : ℤ) : ℂ :=
  ∑ j ∈ range q, Kloosterman.reciprocalPhase q n (j : ZMod q) * f ((x + k) + (j : ℝ) / q)

/-- Complete weighted residue blocks can be summed over every integer translate. Their bound uses
the true Weil completion budget and only the two actual line integrals. -/
theorem reciprocalBlock_summable_norm_and_bound (q : ℕ) [NeZero q] (n : ℤ)
    {f f' : ℝ → ℂ} (hf : Integrable f) (hf' : Integrable f')
    (hd : ∀ t, HasDerivAt f (f' t) t) (x : ℝ) :
    Summable (fun k : ℤ => ‖reciprocalBlock q n f x k‖) ∧
      ‖∑' k : ℤ, reciprocalBlock q n f x k‖ ≤
        completionBudget q n * ((∫ t : ℝ, ‖f t‖) + 2 * ∫ t : ℝ, ‖f' t‖) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hB : 0 ≤ completionBudget q n := by
    unfold completionBudget
    have := Real.log_nonneg hq1
    positivity
  let a : ℝ := x + ((q - 1 : ℕ) : ℝ) / q
  have hs := sampling_norm_summable_and_tsum_le hf hf' hd a
  have hi := hf'.norm.hasSum_intervalIntegral x
  let majorant : ℤ → ℝ := fun k => completionBudget q n *
    (‖f (a + k)‖ + ∫ t in (x + k)..(x + k) + 1, ‖f' t‖)
  have hmajorant : Summable majorant := (hs.1.add hi.summable).mul_left _
  have hpoint (k : ℤ) : ‖reciprocalBlock q n f x k‖ ≤ majorant k := by
    have hh := norm_weighted_reciprocal_le q n (fun j => f ((x + k) + (j : ℝ) / q))
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hB
    have hend : (x + (k : ℝ)) + ((q - 1 : ℕ) : ℝ) / q = a + k := by dsimp [a]; ring
    rw [hend]
    apply add_le_add le_rfl
    exact finite_variation_le_integral hf' hd (NeZero.pos q) (x + k)
  have hsum : Summable (fun k : ℤ => ‖reciprocalBlock q n f x k‖) :=
    hmajorant.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  refine ⟨hsum, ?_⟩
  apply (norm_tsum_le_tsum_norm hsum).trans
  apply (hsum.tsum_le_tsum hpoint hmajorant).trans
  calc
    (∑' k : ℤ, majorant k) = completionBudget q n *
        ((∑' k : ℤ, ‖f (a + k)‖) + ∫ t : ℝ, ‖f' t‖) := by
      unfold majorant
      rw [tsum_mul_left, hs.1.tsum_add hi.summable, hi.tsum_eq]
    _ ≤ completionBudget q n *
        (((∫ t : ℝ, ‖f t‖) + ∫ t : ℝ, ‖f' t‖) + ∫ t : ℝ, ‖f' t‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hs.2 le_rfl) hB
    _ = _ := by ring

end

end Erdos287.HolomorphicPoincare
