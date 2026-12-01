import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.CoprimeGeometry

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26 DICutoff.order

def actualUnitMovingPairCutoff {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux r₁ r₂ : ℕ) (M : ℝ)
    (V : Finset ℕ) (β : ℕ → ℕ → ℂ) : ℂ :=
  ∑ u ∈ Icc 0 ⌈5 * M⌉₊, DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) *
    (actualUnitLabelShortRow A e N hN f short aux r₁ V (β u) u *
      star (actualUnitLabelShortRow A e N hN f short aux r₂ V (β u) u))

theorem actualUnitMovingPairCutoff_coprime {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (s aux r₁ r₂ : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℕ → ℂ) :
    actualUnitMovingPairCutoff A e N hN (coprimeWFFactor f s) s aux r₁ r₂ M V β =
      if s.Coprime (r₁ * r₂) then actualUnitMovingPairCutoff A e N hN f s aux r₁ r₂ M V β else 0 := by
  classical
  have he : s.Coprime (r₁ * r₂) ↔ r₁.Coprime s ∧ r₂.Coprime s :=
    (Nat.coprime_comm : s.Coprime (r₁ * r₂) ↔ (r₁ * r₂).Coprime s).trans Nat.coprime_mul_iff_left
  simp only [actualUnitMovingPairCutoff, actualUnitLabelShortRow_coprime_factor, he]
  by_cases h₁ : r₁.Coprime s
  · by_cases h₂ : r₂.Coprime s
    · simp only [ite_eq_left h₁, ite_eq_left h₂, ite_eq_left (And.intro h₁ h₂)]
    · simp only [ite_eq_left h₁, ite_eq_right h₂, ite_eq_right (not_and_of_not_right _ h₂),
        star_zero, mul_zero, sum_const_zero]
  · by_cases h₂ : r₂.Coprime s
    · simp only [ite_eq_right h₁, ite_eq_left h₂, ite_eq_right (not_and_of_not_left _ h₁),
        zero_mul, mul_zero, sum_const_zero]
    · simp only [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right (not_and_of_not_left _ h₁),
        star_zero, zero_mul, mul_zero, sum_const_zero]

theorem actualUnitMovingPairCutoff_bad_label {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (s aux r₁ r₂ : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℕ → ℂ)
    (hg : ¬(actualPoissonLabelGood A e N s aux r₁ ∧ actualPoissonLabelGood A e N s aux r₂)) :
    actualUnitMovingPairCutoff A e N hN f s aux r₁ r₂ M V β = 0 := by
  classical
  by_cases h₁ : actualPoissonLabelGood A e N s aux r₁
  · have h₂ : ¬actualPoissonLabelGood A e N s aux r₂ := fun h₂ ↦ hg ⟨h₁, h₂⟩
    simp only [actualUnitMovingPairCutoff, actualUnitLabelShortRow, dite_eq_right h₂,
      star_zero, mul_zero, sum_const_zero]
  · simp only [actualUnitMovingPairCutoff, actualUnitLabelShortRow, dite_eq_right h₁,
      zero_mul, mul_zero, sum_const_zero]

theorem actualUnitMovingPairCutoff_complete_c {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (s aux r₁ r₂ : ℕ) (hs : 0 < s) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (M : ℝ) (V : Finset ℕ) (β : ℕ → ℕ → ℂ) :
    actualUnitMovingPairCutoff A e N hN (coprimeWFFactor f s) s aux r₁ r₂ M V β =
      if actualPoissonLabelGood A e N 1 aux r₁ ∧ actualPoissonLabelGood A e N 1 aux r₂ ∧
          s.Coprime (unitCarrierCoprimeLevel A e aux r₁ r₂) then
        actualUnitMovingPairCutoff A e N hN f s aux r₁ r₂ M V β else 0 := by
  classical
  rw [actualUnitMovingPairCutoff_coprime]
  have he := actualPoissonPairGood_complete_moduli A e N s aux r₁ r₂ hs hr₁ hr₂
  by_cases hm : s.Coprime (r₁ * r₂)
  · rw [ite_eq_left hm]
    by_cases hg : actualPoissonLabelGood A e N s aux r₁ ∧ actualPoissonLabelGood A e N s aux r₂
    · exact (ite_eq_left (he.mp ⟨hg.1, hg.2, hm⟩)).symm
    · rw [actualUnitMovingPairCutoff_bad_label A e N hN f s aux r₁ r₂ M V β hg]
      simp only [ite_self]
  · rw [ite_eq_right hm]
    have hn : ¬(actualPoissonLabelGood A e N 1 aux r₁ ∧ actualPoissonLabelGood A e N 1 aux r₂ ∧
        s.Coprime (unitCarrierCoprimeLevel A e aux r₁ r₂)) := fun h ↦ hm (he.mpr h).2.2
    rw [ite_eq_right hn]

theorem actualAuxUnitMovingSquare_eq_pairs {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (s aux : ℕ) (T V : Finset ℕ) (β : ℕ → ℕ → ℂ) (M : ℝ) :
    (smoothRowSquare M (fun u ↦ actualAuxUnitShortRow A e N hN f {aux} T V (β u) s u) : ℂ) =
      ∑ r₁ ∈ T, ∑ r₂ ∈ T, actualUnitMovingPairCutoff A e N hN f s aux r₁ r₂ M V β := by
  classical
  simp only [actualAuxUnitShortRow, sum_singleton]
  exact finite_smooth_row_pairs T (fun r u ↦ actualUnitLabelShortRow A e N hN f s aux r V (β u) u) M

theorem actualAuxUnitMovingSquares_complete_c {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (aux : ℕ) (C T V : Finset ℕ) (w : ℕ → ℂ)
    (hC : ∀ c ∈ C, 0 < c) (hT : ∀ r ∈ T, 0 < r) (β : ℕ → ℕ → ℂ) (M : ℝ) :
    (∑ c ∈ C, w c * (smoothRowSquare M (fun u ↦
      actualAuxUnitShortRow A e N hN (coprimeWFFactor f c) {aux} T V (β u) c u) : ℂ)) =
      ∑ r₁ ∈ T, ∑ r₂ ∈ T,
        if actualPoissonLabelGood A e N 1 aux r₁ ∧ actualPoissonLabelGood A e N 1 aux r₂ then
          ∑ c ∈ C.filter (fun c ↦ c.Coprime (unitCarrierCoprimeLevel A e aux r₁ r₂)),
            w c * actualUnitMovingPairCutoff A e N hN f c aux r₁ r₂ M V β else 0 := by
  classical
  simp only [actualAuxUnitMovingSquare_eq_pairs, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r₁ hr₁
  rw [sum_comm]
  apply sum_congr rfl
  intro r₂ hr₂
  have he : ∀ c ∈ C, actualUnitMovingPairCutoff A e N hN (coprimeWFFactor f c) c aux r₁ r₂ M V β =
      if actualPoissonLabelGood A e N 1 aux r₁ ∧ actualPoissonLabelGood A e N 1 aux r₂ ∧
          c.Coprime (unitCarrierCoprimeLevel A e aux r₁ r₂) then
        actualUnitMovingPairCutoff A e N hN f c aux r₁ r₂ M V β else 0 :=
    fun c hc ↦ actualUnitMovingPairCutoff_complete_c A e N hN f c aux r₁ r₂ (hC c hc)
      (hT r₁ hr₁) (hT r₂ hr₂) M V β
  trans ∑ c ∈ C, w c * (if actualPoissonLabelGood A e N 1 aux r₁ ∧
      actualPoissonLabelGood A e N 1 aux r₂ ∧ c.Coprime (unitCarrierCoprimeLevel A e aux r₁ r₂) then
      actualUnitMovingPairCutoff A e N hN f c aux r₁ r₂ M V β else 0)
  · exact sum_congr rfl (fun c hc ↦ congrArg (w c * ·) (he c hc))
  · by_cases hg : actualPoissonLabelGood A e N 1 aux r₁ ∧ actualPoissonLabelGood A e N 1 aux r₂
    · rw [ite_eq_left hg, sum_filter]
      apply sum_congr rfl
      intro c hc
      have hp : (actualPoissonLabelGood A e N 1 aux r₁ ∧ actualPoissonLabelGood A e N 1 aux r₂ ∧
          c.Coprime (unitCarrierCoprimeLevel A e aux r₁ r₂)) ↔
          c.Coprime (unitCarrierCoprimeLevel A e aux r₁ r₂) := by tauto
      by_cases hc : c.Coprime (unitCarrierCoprimeLevel A e aux r₁ r₂)
      · rw [ite_eq_left (hp.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (fun h ↦ hc (hp.mp h)), ite_eq_right hc, mul_zero]
    · rw [ite_eq_right hg]
      apply sum_eq_zero
      intro c hc
      have hp : ¬(actualPoissonLabelGood A e N 1 aux r₁ ∧ actualPoissonLabelGood A e N 1 aux r₂ ∧
          c.Coprime (unitCarrierCoprimeLevel A e aux r₁ r₂)) := fun h ↦ hg ⟨h.1, h.2.1⟩
      rw [ite_eq_right hp, mul_zero]

end

end Erdos287.PairPrimeMoment
