import Erdos287.RootDistributionReduction.ActualUnitRows
import Erdos287.RootDistributionReduction.UnitRootRegularCarrier

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem unitRootShortRow_eq_sum {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (q : ℕ) [NeZero q] (c : ι → ℕ) (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) :
    unitRootShortRow S C q c V β u =
      ∑ v ∈ V, β v * unitRootShortRow S C q c {v} (fun _ ↦ 1) u := by
  classical
  simp only [unitRootShortRow, unitShortColumn, sum_singleton, one_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro a ha
  ring

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem actualUnitLabelShortRow_eq_sum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux r : ℕ) (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) :
    actualUnitLabelShortRow A e N hN f short aux r V β u =
      ∑ v ∈ V, β v * actualUnitLabelShortRow A e N hN f short aux r {v} (fun _ ↦ 1) u := by
  classical
  unfold actualUnitLabelShortRow
  by_cases h : actualPoissonLabelGood A e N short aux r
  · simp only [dite_eq_left h]
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * short))) :=
      ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    exact unitRootShortRow_eq_sum _ _ _ _ _ _ _
  · simp only [dite_eq_right h, mul_zero, sum_const_zero]

def actualUnitColumn {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T : Finset ℕ) (short u v : ℕ) : ℂ :=
  actualUnitShortRow A e N hN f T {v} (fun _ ↦ 1) short u

theorem actualUnitShortRow_eq_sum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℂ) (short u : ℕ) :
    actualUnitShortRow A e N hN f T V β short u =
      ∑ v ∈ V, β v * actualUnitColumn A e N hN f T short u v := by
  classical
  unfold actualUnitShortRow
  calc
    _ = ∑ r ∈ T, ∑ aux ∈ retainedLabelCarrier
        (SinglePrimeMoment.sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
          ∑ v ∈ V, β v * actualUnitLabelShortRow A e N hN f short aux r {v} (fun _ ↦ 1) u := by
      apply sum_congr rfl
      intro r hr
      apply sum_congr rfl
      intro aux haux
      exact actualUnitLabelShortRow_eq_sum A e N hN f short aux r V β u
    _ = _ := by
      rw [finite_two_label_exchange]
      simp only [actualUnitColumn, actualUnitShortRow, mul_sum]

theorem actualUnitShortRow_as_function {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) :
    actualUnitShortRow A e N hN f T V β short =
      fun u ↦ ∑ v ∈ V, β v * actualUnitColumn A e N hN f T short u v :=
  funext (actualUnitShortRow_eq_sum A e N hN f T V β short)

end

end Erdos287.PairPrimeMoment
