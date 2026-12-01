import Erdos287.KuznetsovRadial.SameSignKleinGordonSeries

/-! Exact zero-mass slice and positive-mass Taylor tail of the native Klein–Gordon cosine. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

lemma kleinGordonCosTerm_zero_mass (d p s : ℂ) (j : ℕ) :
    kleinGordonCosTerm d p s (j, 0) = (-1 : ℂ) ^ j * (d * s) ^ (2 * j) / ((2 * j).factorial : ℂ) := by
  simp only [kleinGordonCosTerm, Nat.add_zero, Nat.mul_zero, pow_zero, mul_one,
    Nat.factorial_zero, Nat.cast_one]
  have hj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp

theorem summable_kleinGordonCosTerm_mass_tail (d p s : ℂ) :
    Summable (fun q : ℕ × ℕ => kleinGordonCosTerm d p s (q.1, q.2 + 1)) := by
  have hinj : Function.Injective (fun q : ℕ × ℕ => (q.1, q.2 + 1)) := by
    intro a b hab
    have hh : a.2 + 1 = b.2 + 1 := (Prod.mk.inj hab).2
    exact Prod.ext (Prod.mk.inj hab).1 (Nat.add_right_cancel hh)
  exact (summable_norm_kleinGordonCosTerm d p s).of_norm.comp_injective hinj

theorem kleinGordonCosTerm_tsum_split (d p s : ℂ) :
    (∑' q : ℕ × ℕ, kleinGordonCosTerm d p s q) =
      Complex.cos (d * s) + ∑' q : ℕ × ℕ, kleinGordonCosTerm d p s (q.1, q.2 + 1) := by
  have hf := (summable_norm_kleinGordonCosTerm d p s).of_norm
  have ht := summable_kleinGordonCosTerm_mass_tail d p s
  have hz : Summable (fun j : ℕ => kleinGordonCosTerm d p s (j, 0)) := by
    simpa only [kleinGordonCosTerm_zero_mass] using (Complex.hasSum_cos (d * s)).summable
  have he (j : ℕ) : (∑' k : ℕ, kleinGordonCosTerm d p s (j, k)) =
      kleinGordonCosTerm d p s (j, 0) + ∑' k : ℕ, kleinGordonCosTerm d p s (j, k + 1) := by
    simpa only [Finset.sum_range_one] using ((hf.prod_factor j).sum_add_tsum_nat_add 1).symm
  rw [hf.tsum_prod]
  simp_rw [he]
  rw [hz.tsum_add ht.prod, ← ht.tsum_prod]
  simp only [kleinGordonCosTerm_zero_mass]
  rw [(Complex.hasSum_cos (d * s)).tsum_eq]

/-- The cosine mass correction is its actual absolutely convergent positive-mass Taylor tail. -/
theorem cos_sqrt_eq_cos_add_mass_tail (d p s : ℝ) :
    Complex.cos (((s * Real.sqrt (d ^ 2 + p ^ 2) : ℝ) : ℂ)) =
      Complex.cos (((d * s : ℝ) : ℂ)) +
        ∑' q : ℕ × ℕ, kleinGordonCosTerm (d : ℂ) (p : ℂ) (s : ℂ) (q.1, q.2 + 1) := by
  rw [cos_sqrt_eq_tsum_kleinGordon, kleinGordonCosTerm_tsum_split, Complex.ofReal_mul]

end

end Erdos287.KuznetsovRadial
