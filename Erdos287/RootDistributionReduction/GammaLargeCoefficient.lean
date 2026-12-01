import Erdos287.RootDistributionReduction.RhoUnitPayment
import Erdos287.RootDistributionReduction.TypeIVeryLongWindow

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

def gammaLargeCoefficient {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun q ↦ if ⌊N ^ (49 / 100 : ℝ)⌋₊ < q then actualRhoTwoStageCoefficient A e N hN L R q else 0,
    by simp⟩

theorem gammaLargeCoefficient_apply {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R q : ℕ) : gammaLargeCoefficient A e N hN L R q =
      if ⌊N ^ (49 / 100 : ℝ)⌋₊ < q then actualRhoTwoStageCoefficient A e N hN L R q else 0 := rfl

theorem gammaLargeCoefficient_support {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) {q : ℕ} (hq : gammaLargeCoefficient A e N hN L R q ≠ 0) :
    q ∈ (fusedSieveCarrier N).filter (fun q ↦ ⌊N ^ (49 / 100 : ℝ)⌋₊ < q) ∧ Squarefree q := by
  classical
  rw [gammaLargeCoefficient_apply] at hq
  split_ifs at hq with hlarge
  · exact ⟨mem_filter.mpr ⟨actualRhoTwoStageCoefficient_support_M26 A e N hN L R hq, hlarge⟩,
      actualRhoTwoStageCoefficient_squarefree A e N hN L R hq⟩
  · exact (hq rfl).elim

theorem squarefree_gammaLargeCoefficient {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) : squarefreeArithmeticFactor (gammaLargeCoefficient A e N hN L R) = gammaLargeCoefficient A e N hN L R := by
  ext q
  rw [squarefreeArithmeticFactor_apply]
  by_cases hq : gammaLargeCoefficient A e N hN L R q = 0
  · simp only [hq, ite_self]
  · exact ite_eq_left (gammaLargeCoefficient_support A e N hN L R hq).2

theorem gammaLargeCoefficient_divisor_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R q : ℕ) : ‖gammaLargeCoefficient A e N hN L R q‖ ≤ (q.divisors.card : ℝ) ^ (10 ^ 18 + 6) := by
  rw [gammaLargeCoefficient_apply]
  split_ifs with hlarge
  · apply (actualRhoTwoStageCoefficient_divisor_bound_M26 A e N hN L R q).trans
    have hq : q ≠ 0 := by omega
    have hτ : (1 : ℝ) ≤ q.divisors.card := by exact_mod_cast one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hq⟩
    exact pow_le_pow_right₀ hτ (by norm_num)
  · simp only [norm_zero]
    positivity

/-- The only remaining coefficient is the literal large-Γ coefficient,
on a fixed concrete positive carrier that contains its full support. -/
theorem canonicalGammaLargeUnitPrimeError_eq_fixed_carrier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R t : ℕ) :
    canonicalGammaLargeUnitPrimeError A e N hN L R t =
      ∑ q ∈ typeIWFCarrier N, gammaLargeCoefficient A e N hN L R q *
        canonicalRetainedUnitPrefixError A e N hN q (A.primeForm (e (.inl 0)) L) t := by
  classical
  let Q := (fusedSieveCarrier N).filter (fun q ↦ ⌊N ^ (49 / 100 : ℝ)⌋₊ < q)
  have hsub : Q ⊆ typeIWFCarrier N := by
    intro q hq
    have hh := fusedSieveCarrier_bounds (one_lt_of_M26_quarter_le hN).le (mem_filter.mp hq).1
    exact mem_Icc.mpr ⟨hh.1, Nat.le_floor hh.2⟩
  have he : canonicalGammaLargeUnitPrimeError A e N hN L R t =
      ∑ q ∈ Q, gammaLargeCoefficient A e N hN L R q *
        canonicalRetainedUnitPrefixError A e N hN q (A.primeForm (e (.inl 0)) L) t := by
    unfold canonicalGammaLargeUnitPrimeError canonicalWeightedUnitPrefix
    apply sum_congr rfl
    intro q hq
    rw [gammaLargeCoefficient_apply, ite_eq_left (mem_filter.mp hq).2]
  rw [he]
  apply sum_subset hsub
  intro q hq hnot
  have hz : gammaLargeCoefficient A e N hN L R q = 0 := by
    by_contra hnonzero
    exact hnot (gammaLargeCoefficient_support A e N hN L R hnonzero).1
  rw [hz, zero_mul]

end

end Erdos287.PairPrimeMoment
