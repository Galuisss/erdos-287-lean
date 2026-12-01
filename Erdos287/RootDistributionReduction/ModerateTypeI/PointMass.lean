import Erdos287.RootDistributionReduction.ModerateTypeI.FirstPoisson
import Erdos287.RootDistributionReduction.WeightBounds

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

def retainedDivisorTupleBox {k n : ℕ} (A : IntegerTemplate k)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (z : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun l ↦ (A.primeForm (e (.inr l)) z).divisors)

def retainedCRTPointTupleMass {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (q m : ℕ) : ℝ := by
  classical
  exact ∑ d ∈ lam.support, ∑ f ∈ lam.support,
    if retainedCRTCondition A U e q m (d, f) then |lam d * lam f| else 0

theorem retainedCRTPointTupleMass_bound {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ)
    (hlam : ∀ d, |lam d| ≤ 1) (q m : ℕ) (hm : 1 ≤ m) :
    retainedCRTPointTupleMass A U e lam q m ≤
      if q ∣ A.primeForm (e (.inl 1)) (primeClassParameter A (e (.inl 0)) m) then
        ((retainedDivisorTupleBox A e (primeClassParameter A (e (.inl 0)) m)).card : ℝ) ^ 2 else 0 := by
  classical
  let C := (lam.support ×ˢ lam.support).filter (retainedCRTCondition A U e q m)
  let D := retainedDivisorTupleBox A e (primeClassParameter A (e (.inl 0)) m)
  have hroot (p : (Fin n → ℕ) × (Fin n → ℕ)) (hp : p ∈ C) :=
    primeClassParameter_root_conditions A U (e (.inl 0)) (e (.inl 1))
      (extendDivisor e p.1) (extendDivisor e p.2) q m hm
      (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2
  have hCD : C ⊆ D ×ˢ D := by
    intro p hp
    have hh := hroot p hp
    have hcoord (l : Fin n) : Nat.lcm (p.1 l) (p.2 l) ∣ A.primeForm (e (.inr l))
        (primeClassParameter A (e (.inl 0)) m) := by
      simpa only [extendDivisor_retained] using hh.2.2 (e (.inr l))
    apply mem_product.mpr
    constructor
    · apply Fintype.mem_piFinset.mpr
      intro l
      exact Nat.mem_divisors.mpr ⟨(Nat.dvd_lcm_left _ _).trans (hcoord l),
        (lt_of_le_of_lt (Nat.zero_le _) (primeForm_gt_variable A _ _)).ne'⟩
    · apply Fintype.mem_piFinset.mpr
      intro l
      exact Nat.mem_divisors.mpr ⟨(Nat.dvd_lcm_right _ _).trans (hcoord l),
        (lt_of_le_of_lt (Nat.zero_le _) (primeForm_gt_variable A _ _)).ne'⟩
  have he : retainedCRTPointTupleMass A U e lam q m = ∑ p ∈ C, |lam p.1 * lam p.2| := by
    simp only [retainedCRTPointTupleMass, C, sum_filter, sum_product]
  rw [he]
  by_cases hq : q ∣ A.primeForm (e (.inl 1)) (primeClassParameter A (e (.inl 0)) m)
  · rw [ite_eq_left hq]
    calc
      _ ≤ ∑ _p ∈ C, (1 : ℝ) := sum_le_sum (fun p hp ↦ by
        rw [abs_mul]
        exact (mul_le_mul (hlam p.1) (hlam p.2) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num))
      _ = (C.card : ℝ) := by simp
      _ ≤ (D.card : ℝ) ^ 2 := by exact_mod_cast (card_le_card hCD).trans_eq (by rw [card_product]; ring)
  · rw [ite_eq_right hq]
    apply le_of_eq
    apply sum_eq_zero
    intro p hp
    exact (hq (hroot p hp).2.1).elim

theorem retainedCRTLabel_abs_mass_eq_tupleMass {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (q m : ℕ) :
    (∑ aux ∈ retainedLabelCarrier lam.support,
      ∑ p ∈ retainedCRTLabelFiber A U e lam.support q m aux, |lam p.1 * lam p.2|) =
      retainedCRTPointTupleMass A U e lam q m := by
  classical
  have hfiber (aux : ℕ) : retainedCRTLabelFiber A U e lam.support q m aux =
      (lam.support ×ˢ lam.support).filter (fun p ↦ retainedCRTCondition A U e q m p ∧
        (∏ l, Nat.lcm (p.1 l) (p.2 l)) = aux) := by
    ext p
    simp only [retainedCRTLabelFiber, mem_filter]
    exact and_congr_right (fun _ ↦ and_comm)
  simp_rw [hfiber]
  simpa only [retainedLabelCarrier, sum_product, mul_one, retainedCRTPointTupleMass] using
    sum_label_fibers (lam.support ×ˢ lam.support) (retainedCRTCondition A U e q m)
      (fun p ↦ ∏ l, Nat.lcm (p.1 l) (p.2 l)) (fun p ↦ |lam p.1 * lam p.2|) (fun _ ↦ (1 : ℝ))

theorem rootColumnCoefficient_aux_norm_sum_bound {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (q m : ℕ) :
    (∑ aux ∈ retainedLabelCarrier lam.support, ‖rootColumnCoefficient A U e lam f 1 m 1 aux q‖) ≤
      retainedCRTPointTupleMass A U e lam q m * ‖squarefreeArithmeticFactor f q‖ := by
  simp only [rootColumnCoefficient, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ∑ aux ∈ retainedLabelCarrier lam.support,
        (∑ p ∈ retainedCRTLabelFiber A U e lam.support q m aux, |lam p.1 * lam p.2|) *
          ‖squarefreeArithmeticFactor f q‖ := by
      apply sum_le_sum
      intro aux haux
      exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (norm_nonneg _)
    _ = _ := by rw [← sum_mul, retainedCRTLabel_abs_mass_eq_tupleMass]

end

end Erdos287.PairPrimeMoment
