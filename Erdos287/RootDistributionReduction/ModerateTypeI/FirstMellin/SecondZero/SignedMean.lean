import Erdos287.DIZeroFrequency.Block

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem sum_natAbs_le_twice (S : Finset ℤ) (L : ℕ)
    (hzero : ∀ w ∈ S, w ≠ 0) (hL : ∀ w ∈ S, w.natAbs ≤ L)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ w ∈ S, f w.natAbs) ≤ 2 * ∑ n ∈ Ioc 0 L, f n := by
  let P := S.filter (fun w => 0 < w)
  let Q := S.filter (fun w => w < 0)
  have hcover : P ∪ Q = S := by
    ext w
    simp only [P, Q, mem_union, mem_filter]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw
      have hw0 := hzero w hw
      by_cases h : 0 < w
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, by omega⟩
  have hdisj : Disjoint P Q := disjoint_left.mpr fun w hp hq => by
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    omega
  have hpos : Set.InjOn Int.natAbs (P : Set ℤ) := by
    intro a ha b hb hab
    have ha0 := (mem_filter.mp ha).2
    have hb0 := (mem_filter.mp hb).2
    have h := congrArg (fun n : ℕ => (n : ℤ)) hab
    simpa only [Int.natCast_natAbs, abs_of_pos ha0, abs_of_pos hb0] using h
  have hneg : Set.InjOn Int.natAbs (Q : Set ℤ) := by
    intro a ha b hb hab
    have ha0 := (mem_filter.mp ha).2
    have hb0 := (mem_filter.mp hb).2
    have h := congrArg (fun n : ℕ => (n : ℤ)) hab
    simp only [Int.natCast_natAbs, abs_of_neg ha0, abs_of_neg hb0] at h
    exact neg_injective h
  have hsub (T : Finset ℤ) (hT : T ⊆ S) (hi : Set.InjOn Int.natAbs (T : Set ℤ)) :
      (∑ w ∈ T, f w.natAbs) ≤ ∑ n ∈ Ioc 0 L, f n := by
    calc
      _ = ∑ n ∈ T.image Int.natAbs, f n := (sum_image hi).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hn
          exact mem_Ioc.mpr ⟨Int.natAbs_pos.mpr (hzero w (hT hw)), hL w (hT hw)⟩
        · intro n hn _
          exact hf n
  calc
    _ = ∑ w ∈ P ∪ Q, f w.natAbs := by rw [hcover]
    _ = (∑ w ∈ P, f w.natAbs) + ∑ w ∈ Q, f w.natAbs := sum_union hdisj
    _ ≤ (∑ n ∈ Ioc 0 L, f n) + ∑ n ∈ Ioc 0 L, f n :=
      add_le_add (hsub P (filter_subset _ _) hpos) (hsub Q (filter_subset _ _) hneg)
    _ = _ := by ring

/-- Signed Ramanujan gcd energy on the actual fourfold dyadic modulus range. -/
theorem secondZero_signed_gcd_mean (V : Finset ℕ+) (W : Finset ℤ) {V₀ W₀ : ℝ}
    (hV₀ : 1 ≤ V₀) (hW₀ : 1 ≤ W₀)
    (hV : ∀ v ∈ V, V₀ ≤ (v : ℝ) ∧ (v : ℝ) ≤ 4 * V₀)
    (hzero : ∀ w ∈ W, w ≠ 0) (hW : ∀ w ∈ W, (w.natAbs : ℝ) ≤ W₀) :
    (∑ v ∈ V, ∑ w ∈ W,
      ((w.natAbs.gcd (v : ℕ) : ℝ) * (w.natAbs.divisors.card : ℝ) / (v : ℝ)) ^ 2) ≤
      32 * W₀ * (1 + Real.log W₀) ^ 3 * (1 + Real.log (4 * V₀)) ^ 3 := by
  have hVpos : 0 < V₀ := by linarith
  have hmap : V.image (fun v : ℕ+ => (v : ℕ)) ⊆ Ioc 0 ⌊4 * V₀⌋₊ := by
    intro n hn
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hn
    exact mem_Ioc.mpr ⟨v.pos, Nat.le_floor (hV v hv).2⟩
  have hnat (v : ℕ+) :
      (∑ w ∈ W, ((w.natAbs.gcd (v : ℕ) : ℝ) * (w.natAbs.divisors.card : ℝ) / (v : ℝ)) ^ 2) ≤
        2 * ∑ n ∈ Ioc 0 ⌊W₀⌋₊, ((n.gcd (v : ℕ) : ℝ) * (n.divisors.card : ℝ) / (v : ℝ)) ^ 2 :=
    sum_natAbs_le_twice W _ hzero (fun w hw => Nat.le_floor (hW w hw))
      (fun n => ((n.gcd (v : ℕ) : ℝ) * (n.divisors.card : ℝ) / (v : ℝ)) ^ 2)
      (fun _ => sq_nonneg _)
  calc
    _ ≤ ∑ v ∈ V, 2 * ∑ n ∈ Ioc 0 ⌊W₀⌋₊,
        ((n.gcd (v : ℕ) : ℝ) * (n.divisors.card : ℝ) / (v : ℝ)) ^ 2 :=
      sum_le_sum fun v _ => hnat v
    _ ≤ ∑ v ∈ V, 2 * ∑ n ∈ Ioc 0 ⌊W₀⌋₊,
        (n.gcd (v : ℕ) : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ 2 / V₀ ^ 2 := by
      apply sum_le_sum
      intro v hv
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro n hn
      rw [div_pow, mul_pow]
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hVpos)
        (pow_le_pow_left₀ (by linarith) (hV v hv).1 2)
    _ = (2 / V₀ ^ 2) * (∑ v ∈ V.image (fun v : ℕ+ => (v : ℕ)), ∑ n ∈ Ioc 0 ⌊W₀⌋₊,
        (n.gcd v : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ 2) := by
      rw [sum_image (g := fun v : ℕ+ => (v : ℕ))
        (fun _ _ _ _ he => Subtype.ext he)]
      simp only [div_eq_mul_inv, mul_sum, sum_mul]
      apply sum_congr rfl
      intro v hv
      apply sum_congr rfl
      intro n hn
      ring
    _ ≤ (2 / V₀ ^ 2) * (∑ v ∈ Ioc 0 ⌊4 * V₀⌋₊, ∑ n ∈ Ioc 0 ⌊W₀⌋₊,
        (n.gcd v : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => sum_nonneg fun _ _ => by positivity)
    _ ≤ (2 / V₀ ^ 2) *
        (W₀ * (4 * V₀) ^ 2 * (1 + Real.log W₀) ^ 3 * (1 + Real.log (4 * V₀)) ^ 3) :=
      mul_le_mul_of_nonneg_left
        (DIZeroFrequency.sum_gcd_sq_divisor_sq_le (by linarith) hW₀) (by positivity)
    _ = _ := by field_simp; ring

end
end Erdos287.PairPrimeMoment
