import Erdos287.SinglePrimeMoment.MarkedCappedEuler

namespace Erdos287.SinglePrimeMoment

noncomputable section

open BFMCoefficients ZeroMomentMellin

local instance smallEulerSupportDecidable (p : Prop) : Decidable p := Classical.propDecidable p

def coordinatePrimeSupport (y : ℕ) (d : ℕ) : Prop := ∀ p ∈ d.primeFactors, p ≤ y

theorem assemble_coordinate_support_iff {k W : ℕ} (a : PrimeDecoration k W) (j : Fin k) (y : ℕ) :
    (coordinatePrimeSupport y ((assemble a).1 j) ∧ coordinatePrimeSupport y ((assemble a).2 j)) ↔
      ∀ p ∈ a.support, stateAllowed j (a p) ∨ (p : ℕ) ≤ y := by
  have hl0 : (assemble a).1 j ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ ↦ p.property.1.ne_zero)
  have hr0 : (assemble a).2 j ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ ↦ p.property.1.ne_zero)
  constructor
  · rintro ⟨hl, hr⟩ p hp
    cases hv : a p with
    | absent => exact Or.inl trivial
    | left r =>
      by_cases hrj : r = j
      · subst r
        exact Or.inr (hl p (Nat.mem_primeFactors.mpr ⟨p.property.1,
          (prime_dvd_assemble_left a p j).mpr (Or.inl hv), hl0⟩))
      · exact Or.inl hrj
    | right r =>
      by_cases hrj : r = j
      · subst r
        exact Or.inr (hr p (Nat.mem_primeFactors.mpr ⟨p.property.1,
          (prime_dvd_assemble_right a p j).mpr (Or.inl hv), hr0⟩))
      · exact Or.inl hrj
    | both r =>
      by_cases hrj : r = j
      · subst r
        exact Or.inr (hl p (Nat.mem_primeFactors.mpr ⟨p.property.1,
          (prime_dvd_assemble_left a p j).mpr (Or.inr hv), hl0⟩))
      · exact Or.inl hrj
  · intro ha
    constructor
    · intro p hp
      obtain ⟨hprime, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
      have hpW : ¬p ∣ W := by
        intro hdW
        have hc := product_primes_coprime (leftPrimes a j)
        exact hprime.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpdvd hdW)
      let q : OutsidePrime W := ⟨p, hprime, hpW⟩
      have hb := (prime_dvd_assemble_left a q j).mp hpdvd
      have hq : q ∈ a.support := Finsupp.mem_support_iff.mpr (by
        change a q ≠ .absent
        rcases hb with h | h <;> rw [h] <;> intro hz <;> cases hz)
      rcases ha q hq with hallow | hle
      · rcases hb with h | h <;> simp [h, stateAllowed] at hallow
      · exact hle
    · intro p hp
      obtain ⟨hprime, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
      have hpW : ¬p ∣ W := by
        intro hdW
        have hc := product_primes_coprime (rightPrimes a j)
        exact hprime.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpdvd hdW)
      let q : OutsidePrime W := ⟨p, hprime, hpW⟩
      have hb := (prime_dvd_assemble_right a q j).mp hpdvd
      have hq : q ∈ a.support := Finsupp.mem_support_iff.mpr (by
        change a q ≠ .absent
        rcases hb with h | h <;> rw [h] <;> intro hz <;> cases hz)
      rcases ha q hq with hallow | hle
      · rcases hb with h | h <;> simp [h, stateAllowed] at hallow
      · exact hle

def smallCappedDirichletTerm {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k) (y : ℕ) (N : ℝ)
    (x : (Fin k → ℕ) × (Fin k → ℕ)) (s t : Fin k → ℝ) : ℂ :=
  if coordinatePrimeSupport y (x.1 j) ∧ coordinatePrimeSupport y (x.2 j) then
    primeDirichletTerm A U i N x s t else 0

theorem markedCappedStateWeight_eq {k : ℕ} (N : ℝ) (y : ℕ) (i j : Fin k) (p : ℕ) (v : PrimeState k)
    (s t : Fin k → ℝ) :
    markedCappedStateWeight N y i j p v s t =
      if stateAllowed j v ∨ p ≤ y then primeStateWeight N i p v s t else 0 := by
  by_cases hp : p ≤ y <;> by_cases hv : stateAllowed j v <;>
    simp [markedCappedStateWeight, twoMarkedStateWeight, hp, hv]

theorem smallCappedDirichletTerm_assemble_product {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (y : ℕ) (N : ℝ) (a : PrimeDecoration k (preSieveModulus U A.modulus)) (s t : Fin k → ℝ) :
    smallCappedDirichletTerm A U i j y N (assemble a) s t =
      ((preSieveModulus U A.modulus).totient : ℂ)⁻¹ *
        decorationProduct (fun (p : OutsidePrime (preSieveModulus U A.modulus)) v ↦ markedCappedStateWeight N y i j p v s t) a := by
  unfold smallCappedDirichletTerm
  by_cases hs : coordinatePrimeSupport y ((assemble a).1 j) ∧ coordinatePrimeSupport y ((assemble a).2 j)
  · rw [ite_eq_left hs, primeDirichletTerm_assemble_product]
    congr 1
    unfold decorationProduct
    apply Finset.prod_congr rfl
    intro p hp
    change primeStateWeight N i p (a p) s t = markedCappedStateWeight N y i j p (a p) s t
    rw [markedCappedStateWeight_eq, ite_eq_left ((assemble_coordinate_support_iff a j y).mp hs p hp)]
  · rw [ite_eq_right hs]
    have hbad : ∃ p ∈ a.support, ¬(stateAllowed j (a p) ∨ (p : ℕ) ≤ y) := by
      simpa only [not_forall, exists_prop] using mt (assemble_coordinate_support_iff a j y).mpr hs
    obtain ⟨p, hp, hbad⟩ := hbad
    have hz : markedCappedStateWeight N y i j p (a p) s t = 0 := by
      rw [markedCappedStateWeight_eq, ite_eq_right hbad]
    rw [decorationProduct, Finset.prod_eq_zero hp hz, mul_zero]

theorem smallCappedDirichletTerm_tsum_eulerProduct {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (y : ℕ) {N : ℝ} (hN : 1 < N) (s t : Fin k → ℝ) :
    (∑' x, smallCappedDirichletTerm A U i j y N x s t) =
      ((preSieveModulus U A.modulus).totient : ℂ)⁻¹ *
        ∏' p : OutsidePrime (preSieveModulus U A.modulus), markedCappedPrimeFactor N y i j p s t := by
  have ht : (∑' a : PrimeDecoration k (preSieveModulus U A.modulus), smallCappedDirichletTerm A U i j y N (assemble a) s t) =
      ∑' x, smallCappedDirichletTerm A U i j y N x s t := by
    apply (assemble_injective (k := k) (W := preSieveModulus U A.modulus)).tsum_eq
      (f := fun x ↦ smallCappedDirichletTerm A U i j y N x s t)
    intro x hx
    have hp : primeDirichletTerm A U i N x s t ≠ 0 := by
      change smallCappedDirichletTerm A U i j y N x s t ≠ 0 at hx
      unfold smallCappedDirichletTerm at hx
      split_ifs at hx
      · exact hx
      · exact (hx rfl).elim
    exact primeDirichletTerm_nonzero_range A U i N hp
  rw [← ht]
  simp_rw [smallCappedDirichletTerm_assemble_product]
  rw [tsum_mul_left]
  congr 1
  exact (markedCappedPrimeFactors_hasProd hN y i j s t).tprod_eq.symm

end

end Erdos287.SinglePrimeMoment
