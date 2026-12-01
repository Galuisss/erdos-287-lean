import Erdos287.RootDistributionReduction.FiniteConvolution
import Erdos287.RootDistributionReduction.HBSeparatedRoot

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem finite_pair_sum_dyadic_split (f g : ArithmeticFunction ℝ) (P : Finset (ℕ × ℕ)) (B : ℕ)
    (hP : ∀ p ∈ P, p.1 ≤ B ∧ p.2 ≤ B) (w : ℕ × ℕ → ℂ) :
    (∑ p ∈ P, (f p.1 : ℂ) * (g p.2 : ℂ) * w p) =
      ∑ a ∈ Finset.range (Nat.log 2 B + 1), ∑ b ∈ Finset.range (Nat.log 2 B + 1),
        ∑ p ∈ P, (dyadicArithmeticFactor f a p.1 : ℂ) * (dyadicArithmeticFactor g b p.2 : ℂ) * w p := by
  classical
  calc
    _ = ∑ p ∈ P, ∑ a ∈ Finset.range (Nat.log 2 B + 1), ∑ b ∈ Finset.range (Nat.log 2 B + 1),
        (dyadicArithmeticFactor f a p.1 : ℂ) * (dyadicArithmeticFactor g b p.2 : ℂ) * w p := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← dyadicArithmeticFactor_sum (hP p hp).1 f, ← dyadicArithmeticFactor_sum (hP p hp).2 g]
      simp only [complex_finset_sum, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = ∑ a ∈ Finset.range (Nat.log 2 B + 1), ∑ p ∈ P, ∑ b ∈ Finset.range (Nat.log 2 B + 1),
        (dyadicArithmeticFactor f a p.1 : ℂ) * (dyadicArithmeticFactor g b p.2 : ℂ) * w p := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      exact Finset.sum_comm

theorem dyadicArithmeticFactor_nezero_bounds (f : ArithmeticFunction ℝ) (b n : ℕ)
    (hn : dyadicArithmeticFactor f b n ≠ 0) : 2 ^ b ≤ n ∧ n < 2 ^ (b + 1) := by
  classical
  have hmem : n ∈ Finset.Ico (2 ^ b) (2 ^ (b + 1)) := by
    by_contra hnot
    exact hn (ite_eq_right hnot)
  exact Finset.mem_Ico.mp hmem

theorem finite_pair_sum_restrict_boxes (f g : ArithmeticFunction ℝ) (P : Finset (ℕ × ℕ))
    (a b : ℕ) (w : ℕ × ℕ → ℂ) :
    (∑ p ∈ P, (dyadicArithmeticFactor f a p.1 : ℂ) * (dyadicArithmeticFactor g b p.2 : ℂ) * w p) =
      ∑ u ∈ Finset.Ico (2 ^ a) (2 ^ (a + 1)), ∑ v ∈ Finset.Ico (2 ^ b) (2 ^ (b + 1)),
        if (u, v) ∈ P then (dyadicArithmeticFactor f a u : ℂ) * (dyadicArithmeticFactor g b v : ℂ) * w (u, v) else 0 := by
  classical
  let Q := Finset.Ico (2 ^ a) (2 ^ (a + 1)) ×ˢ Finset.Ico (2 ^ b) (2 ^ (b + 1))
  have he : P.filter (fun p ↦ p ∈ Q) = Q.filter (fun p ↦ p ∈ P) := by
    ext p
    simp only [Finset.mem_filter, and_comm]
  calc
    _ = ∑ p ∈ P.filter (fun p ↦ p ∈ Q),
        (dyadicArithmeticFactor f a p.1 : ℂ) * (dyadicArithmeticFactor g b p.2 : ℂ) * w p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hnQ
      have hnot : p ∉ Q := fun h ↦ hnQ (Finset.mem_filter.mpr ⟨hp, h⟩)
      have hzero : dyadicArithmeticFactor f a p.1 = 0 ∨ dyadicArithmeticFactor g b p.2 = 0 := by
        by_contra hh
        push Not at hh
        exact hnot (Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr (dyadicArithmeticFactor_nezero_bounds f a p.1 hh.1),
          Finset.mem_Ico.mpr (dyadicArithmeticFactor_nezero_bounds g b p.2 hh.2)⟩)
      rcases hzero with hf | hg
      · simp only [hf, Complex.ofReal_zero, zero_mul]
      · simp only [hg, Complex.ofReal_zero, mul_zero, zero_mul]
    _ = _ := by rw [he, Finset.sum_filter, Finset.sum_product]

theorem dyadic_product_box_eq_Ioc (b : ℕ) :
    Finset.Ico (2 ^ b) (2 ^ (b + 1)) = Finset.Ioc (2 ^ b - 1) ((2 ^ b - 1) + 2 ^ b) := by
  ext n
  have hp : 0 < 2 ^ b := Nat.two_pow_pos b
  simp only [Finset.mem_Ico, Finset.mem_Ioc, pow_succ]
  omega

/-- A second dyadic partition cuts the two independent convolutions into
ratio-two product boxes, retaining the exact original product and CRT conditions. -/
theorem hbSeparatedCongruenceBlock_eq_product_boxes (s : Finset ℕ) (b j : ℕ) (σ : ℝ) (q a : ℕ) :
    hbSeparatedCongruenceBlock s b j σ q a =
      ∑ box ∈ activeFactorBoxes s b j,
        ∑ c ∈ Finset.range (Nat.log 2 (s.sup id) + 1), ∑ d ∈ Finset.range (Nat.log 2 (s.sup id) + 1),
          ∑ u ∈ Finset.Ico (2 ^ c) (2 ^ (c + 1)), ∑ v ∈ Finset.Ico (2 ^ d) (2 ^ (d + 1)),
            if u * v ∈ dyadicSlice s b ∧ u * v ≡ a [MOD q] then
              (dyadicArithmeticFactor (hbBoxLeft (dyadicHBCutoff b) j box (hbBoxOuterSelection σ b j box)) c u : ℂ) *
                (dyadicArithmeticFactor (hbBoxRight (dyadicHBCutoff b) j box (hbBoxOuterSelection σ b j box)) d v : ℂ)
            else 0 := by
  classical
  unfold hbSeparatedCongruenceBlock
  apply Finset.sum_congr rfl
  intro box hbox
  let f := hbBoxLeft (dyadicHBCutoff b) j box (hbBoxOuterSelection σ b j box)
  let g := hbBoxRight (dyadicHBCutoff b) j box (hbBoxOuterSelection σ b j box)
  have he : (∑ p ∈ productPairDomain (dyadicSlice s b),
      if p.1 * p.2 ≡ a [MOD q] then (f p.1 : ℂ) * (g p.2 : ℂ) else 0) =
      ∑ p ∈ productPairDomain (dyadicSlice s b), (f p.1 : ℂ) * (g p.2 : ℂ) *
        (if p.1 * p.2 ≡ a [MOD q] then (1 : ℂ) else 0) := by simp only [mul_ite, mul_one, mul_zero]
  have hP : ∀ p ∈ productPairDomain (dyadicSlice s b), p.1 ≤ s.sup id ∧ p.2 ≤ s.sup id :=
    fun p hp ↦ productPairDomain_coord_bounds (s := dyadicSlice s b) (B := s.sup id)
      (fun m hm ↦ Finset.le_sup (f := id) (Finset.mem_filter.mp hm).1) hp
  rw [he, finite_pair_sum_dyadic_split f g (productPairDomain (dyadicSlice s b)) (s.sup id) hP
    (fun p ↦ if p.1 * p.2 ≡ a [MOD q] then (1 : ℂ) else 0)]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro d hd
  rw [finite_pair_sum_restrict_boxes]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  have hu0 := (Nat.two_pow_pos c).trans_le (Finset.mem_Ico.mp hu).1
  have hv0 := (Nat.two_pow_pos d).trans_le (Finset.mem_Ico.mp hv).1
  simp only [mem_productPairDomain, hu0, hv0, true_and, mul_ite, mul_one, mul_zero]
  by_cases hm : u * v ∈ dyadicSlice s b <;> by_cases hmod : u * v ≡ a [MOD q] <;>
    simp only [hm, hmod, and_self, false_and, and_false, ite_true, ite_false] <;> rfl

end

end Erdos287.PairPrimeMoment
