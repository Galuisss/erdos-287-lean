import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.RawPoint

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients FactorableUpper

theorem weightedRemainder_squarefree_convolution_full_rows (Q : Finset ℕ) (E : ℕ → ℂ)
    (hE : ∀ q, q ∉ Q → E q = 0) (f g : ArithmeticFunction ℂ) (U V : ℝ)
    (hf : ∀ r, f r ≠ 0 → (r : ℝ) ≤ U) (hg : ∀ s, g s ≠ 0 → (s : ℝ) ≤ V) :
    weightedRemainder (Q.filter Squarefree) E (f * g) =
      ∑ r ∈ Icc 1 ⌊U⌋₊, ∑ s ∈ Icc 1 ⌊V⌋₊,
        (if r.Coprime s then (1 : ℂ) else 0) *
          (squarefreeArithmeticFactor f r * squarefreeArithmeticFactor g s * E (r * s)) := by
  classical
  rw [weightedRemainder_squarefree_convolution_bounded Q E f g U V hf hg]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  change (if Squarefree s then g s else 0) *
      ((if Squarefree r then (if r * s ∈ Q ∧ r.Coprime s then f r else 0) else 0) * E (r * s)) = _
  by_cases hq : r * s ∈ Q
  · simp only [squarefreeArithmeticFactor_apply]
    split_ifs <;> simp_all only [true_and, and_true, false_and, and_false, ite_true, ite_false,
      one_mul, zero_mul, mul_zero] <;> first | tauto | ring
  · rw [hE (r * s) hq]
    simp only [mul_zero]

attribute [local irreducible] sieveDimension M26

def unitPairPointKernel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (P : Finset (ℕ × ℕ)) (m q : ℕ) : ℂ :=
  ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
    if (q, aux) ∈ P then unitRootPointKernel A e N hN q aux m else 0

theorem unitPairPointKernel_zero_off {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (P : Finset (ℕ × ℕ)) (m q : ℕ) (hq : q ∉ P.image Prod.fst) :
    unitPairPointKernel A e N hN P m q = 0 := by
  apply sum_eq_zero
  intro aux ha
  exact ite_eq_right (fun h ↦ hq (mem_image.mpr ⟨(q, aux), h, rfl⟩))

theorem unitWFCoprimePoint_eq_weighted_convolution {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (U V : ℝ)
    (hf : ∀ r, f r ≠ 0 → (r : ℝ) ≤ U) (hg : ∀ s, g s ≠ 0 → (s : ℝ) ≤ V) (m : ℕ) :
    unitWFCoprimePoint A e N hN f g P ⌊U⌋₊ ⌊V⌋₊ m =
      weightedRemainder ((P.image Prod.fst).filter Squarefree) (unitPairPointKernel A e N hN P m) (f * g) := by
  classical
  rw [weightedRemainder_squarefree_convolution_full_rows (P.image Prod.fst) (unitPairPointKernel A e N hN P m)
    (unitPairPointKernel_zero_off A e N hN P m) f g U V hf hg]
  unfold unitWFCoprimePoint
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  rw [actualUnitPairPoint_eq_kernel A e N hN f P s r m]
  unfold unitPairPointKernel
  ring

end

end Erdos287.PairPrimeMoment
