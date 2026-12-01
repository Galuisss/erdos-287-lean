import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.HB

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem coprimeWFFactor_pair_mask (f : ArithmeticFunction ℂ) (s r₁ r₂ : ℕ) :
    squarefreeArithmeticFactor (coprimeWFFactor f s) r₁ * star (squarefreeArithmeticFactor (coprimeWFFactor f s) r₂) =
      if s.Coprime (r₁ * r₂) then squarefreeArithmeticFactor f r₁ * star (squarefreeArithmeticFactor f r₂) else 0 := by
  classical
  have hc : s.Coprime (r₁ * r₂) ↔ r₁.Coprime s ∧ r₂.Coprime s := by
    have he : s.Coprime (r₁ * r₂) ↔ (r₁ * r₂).Coprime s := Nat.coprime_comm
    exact he.trans Nat.coprime_mul_iff_left
  simp only [hc]
  change (if Squarefree r₁ then (if r₁.Coprime s then f r₁ else 0) else 0) *
      star (if Squarefree r₂ then (if r₂.Coprime s then f r₂ else 0) else 0) = _
  split_ifs <;> simp_all only [squarefreeArithmeticFactor_apply, ite_true, ite_false,
    true_and, and_true, and_self, and_false, false_and, star_zero, mul_zero, zero_mul] <;> tauto

attribute [local irreducible] sieveDimension M26 DICutoff.order

def unitCarrierCoprimeLevel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (aux r₁ r₂ : ℕ) : ℕ :=
  (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * A.primeSlopes (e (.inl 1))) * (r₁ * r₂)

theorem actualPoissonLabelGood_coprime_factorization {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (s aux r : ℕ) (hs : 0 < s) (hr : 0 < r) :
    actualPoissonLabelGood A e N s aux r ↔
      actualPoissonLabelGood A e N 1 aux r ∧
        s.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * A.primeSlopes (e (.inl 1))) := by
  have hc : s.Coprime (A.primeSlopes (e (.inl 1))) ↔ (A.primeSlopes (e (.inl 1))).Coprime s := Nat.coprime_comm
  have hrs : 0 < r * s := Nat.mul_pos hr hs
  simp only [actualPoissonLabelGood, mul_one, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
    hrs, hr, true_and, and_true, hc]
  tauto

theorem actualPoissonPairGood_complete_moduli {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (s aux r₁ r₂ : ℕ)
    (hs : 0 < s) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (actualPoissonLabelGood A e N s aux r₁ ∧ actualPoissonLabelGood A e N s aux r₂ ∧ s.Coprime (r₁ * r₂)) ↔
      actualPoissonLabelGood A e N 1 aux r₁ ∧ actualPoissonLabelGood A e N 1 aux r₂ ∧
        s.Coprime (unitCarrierCoprimeLevel A e aux r₁ r₂) := by
  rw [actualPoissonLabelGood_coprime_factorization A e N s aux r₁ hs hr₁,
    actualPoissonLabelGood_coprime_factorization A e N s aux r₂ hs hr₂]
  simp only [unitCarrierCoprimeLevel, Nat.coprime_mul_iff_right]
  tauto

theorem actualPoissonPair_complete_carrier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (aux r₁ r₂ : ℕ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (C : Finset ℕ) (hC : ∀ c ∈ C, 0 < c) :
    C.filter (fun c ↦ actualPoissonLabelGood A e N c aux r₁ ∧ actualPoissonLabelGood A e N c aux r₂ ∧ c.Coprime (r₁ * r₂)) =
      if actualPoissonLabelGood A e N 1 aux r₁ ∧ actualPoissonLabelGood A e N 1 aux r₂ then
        C.filter (fun c ↦ c.Coprime (unitCarrierCoprimeLevel A e aux r₁ r₂)) else ∅ := by
  classical
  ext c
  by_cases hc : c ∈ C
  · have he := actualPoissonPairGood_complete_moduli A e N c aux r₁ r₂ (hC c hc) hr₁ hr₂
    by_cases hg : actualPoissonLabelGood A e N 1 aux r₁ ∧ actualPoissonLabelGood A e N 1 aux r₂
    · simp only [ite_eq_left hg, mem_filter, hc, true_and]
      simpa only [hg.1, hg.2, true_and] using he
    · simp only [ite_eq_right hg, Finset.notMem_empty, mem_filter, hc, true_and, iff_false]
      intro hh
      have ht := he.mp hh
      exact hg ⟨ht.1, ht.2.1⟩
  · by_cases hg : actualPoissonLabelGood A e N 1 aux r₁ ∧ actualPoissonLabelGood A e N 1 aux r₂
    · rw [ite_eq_left hg]
      simp only [mem_filter, hc, false_and]
    · rw [ite_eq_right hg]
      simp only [mem_filter, hc, false_and, Finset.notMem_empty]

theorem actualUnitLabelShortRow_coprime_factor {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux r : ℕ) (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) :
    actualUnitLabelShortRow A e N hN (coprimeWFFactor f short) short aux r V β u =
      if r.Coprime short then actualUnitLabelShortRow A e N hN f short aux r V β u else 0 := by
  classical
  have hf : squarefreeArithmeticFactor (coprimeWFFactor f short) r =
      (if r.Coprime short then (1 : ℂ) else 0) * squarefreeArithmeticFactor f r := by
    change (if Squarefree r then (if r.Coprime short then f r else 0) else 0) =
      (if r.Coprime short then (1 : ℂ) else 0) * (if Squarefree r then f r else 0)
    split_ifs <;> ring
  have he := actualUnitLabelShortRow_sf_scaling A e N hN f (coprimeWFFactor f short) short aux r V β u _ hf
  by_cases hc : r.Coprime short
  · rw [ite_eq_left hc] at he ⊢
    simpa only [one_mul] using he
  · rw [ite_eq_right hc] at he ⊢
    simpa only [zero_mul] using he

theorem actualUnitRootPairCutoff_coprime_geometry {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux₁ r₁ aux₂ r₂ : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    actualUnitRootPairCutoff A e N hN (coprimeWFFactor f short) short aux₁ r₁ aux₂ r₂ M V β =
      if short.Coprime (r₁ * r₂) then actualUnitRootPairCutoff A e N hN f short aux₁ r₁ aux₂ r₂ M V β else 0 := by
  classical
  have hc : short.Coprime (r₁ * r₂) ↔ r₁.Coprime short ∧ r₂.Coprime short := by
    have he : short.Coprime (r₁ * r₂) ↔ (r₁ * r₂).Coprime short := Nat.coprime_comm
    exact he.trans Nat.coprime_mul_iff_left
  simp only [hc]
  simp only [actualUnitRootPairCutoff_eq_rows, actualUnitLabelShortRow_coprime_factor]
  by_cases h₁ : r₁.Coprime short
  · by_cases h₂ : r₂.Coprime short
    · simp only [ite_eq_left h₁, ite_eq_left h₂, ite_eq_left (And.intro h₁ h₂)]
    · simp only [ite_eq_left h₁, ite_eq_right h₂, ite_eq_right (not_and_of_not_right _ h₂),
        star_zero, mul_zero, sum_const_zero]
  · by_cases h₂ : r₂.Coprime short
    · simp only [ite_eq_right h₁, ite_eq_left h₂, ite_eq_right (not_and_of_not_left _ h₁),
        zero_mul, mul_zero, sum_const_zero]
    · simp only [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right (not_and_of_not_left _ h₁),
        star_zero, zero_mul, mul_zero, sum_const_zero]

end

end Erdos287.PairPrimeMoment
