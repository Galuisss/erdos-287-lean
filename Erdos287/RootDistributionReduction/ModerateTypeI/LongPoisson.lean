import Erdos287.RootDistributionReduction.ModerateTypeI.PeriodicSchwartz
import Erdos287.RootDistributionReduction.ModerateTypeI.SingleTail
import Erdos287.RootDistributionReduction.ModerateTypeI.CenteredPoint

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

def unitSingleSchwartzFrequency (ψ : 𝓢(ℝ, ℂ)) (q c : ℕ) [NeZero q]
    (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) : ℂ :=
  (q : ℂ)⁻¹ * (𝓕 ψ) ((h : ℝ) / q) * unitSingleCompletedRoot q c V β h

theorem unitSingleSchwartz_poisson (ψ : 𝓢(ℝ, ℂ)) (Y q c : ℕ) [NeZero q]
    (hc : c.Coprime q) (V : Finset ℕ) (β : ℕ → ℂ)
    (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0) :
    (∑ u ∈ Icc 0 Y, ψ u * unitShortColumn V β q c u) =
      ∑' h : ℤ, if h = 0 then 0 else unitSingleSchwartzFrequency ψ q c V β h := by
  classical
  have he : (∑ u ∈ Icc 0 Y, ψ u * unitShortColumn V β q c u) =
      ∑ u ∈ Icc 0 Y, ψ u * unitSingleResidueWeight q c V β (u : ZMod q) := by
    apply sum_congr rfl
    intro u hu
    rw [unitSingleResidueWeight, unitShortColumn_congr _ _ q c _ u (ZMod.natCast_zmod_val _)]
  rw [he, periodicSchwartz_poisson ψ Y q _ hψ]
  apply tsum_congr
  intro h
  rw [periodicSchwartzFrequency, unitSingleResidueWeight_phase q c hc]
  by_cases hh : h = 0
  · subst h
    rw [ite_eq_left rfl, unitSingleCompletedRoot_zero q c hc, mul_zero]
  · rw [ite_eq_right hh]
    rfl

theorem unitRootSchwartz_product_poisson {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (Y q : ℕ) [NeZero q] (c : ι → ℕ) (hc : ∀ a ∈ S, (c a).Coprime q)
    (v : ℕ) (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0) :
    (∑ u ∈ Icc 0 Y, ψ u * unitRootShortRow S C q c {1} (fun _ ↦ 1) (u * v)) =
      ∑ a ∈ S, C a * ∑' h : ℤ, if h = 0 then 0 else unitSingleSchwartzFrequency ψ q (c a) {v} (fun _ ↦ 1) h := by
  classical
  simp only [unitRootShortRow, unitShortColumn, sum_singleton, one_mul,
    typeIResidueTest_product, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [← unitSingleSchwartz_poisson ψ Y q (c a) (hc a ha) {v} (fun _ ↦ 1) hψ]
  simp only [unitShortColumn, sum_singleton, one_mul, mul_sum]
  apply sum_congr rfl
  intro u hu
  ring

attribute [local irreducible] sieveDimension M26

def actualUnitLabelSchwartzPoisson {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (q aux v : ℕ) : ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N 1 aux q then
    letI : NeZero (q * 1) := ⟨h.2.2.2.1.ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (q * 1))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    ∑ a ∈ retainedAuxiliaryRoots A e aux,
      retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux q h.2.1 a *
        ∑' h' : ℤ, if h' = 0 then 0 else unitSingleSchwartzFrequency ψ Q
          (canonicalPrimeResidue A _ e aux (q * 1) a h.2.1 h.2.2.2.2.1) {v} (fun _ ↦ 1) h'
  else 0

theorem actualUnitLabelSchwartzPoisson_eq {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (Y q aux v : ℕ)
    (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0) :
    (∑ u ∈ Icc 0 Y, ψ u * actualUnitLabelShortRow A e N hN f 1 aux q {1} (fun _ ↦ 1) (u * v)) =
      actualUnitLabelSchwartzPoisson A e N hN f ψ q aux v := by
  classical
  unfold actualUnitLabelShortRow actualUnitLabelSchwartzPoisson
  by_cases h : actualPoissonLabelGood A e N 1 aux q
  · simp only [dite_eq_left h]
    letI : NeZero (q * 1) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (q * 1))) :=
      ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    exact unitRootSchwartz_product_poisson _ _ ψ Y _ _ (fun a ha ↦
      canonicalPrimeResidue_coprime A _ e aux (q * 1) a h.2.1 h.2.2.2.2.1 h.2.2.2.2.2 ha) v hψ
  · simp only [dite_eq_right h, mul_zero, sum_const_zero]

theorem actualUnitPointOnPairs_schwartz_poisson {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (S : Finset (ℕ × ℕ)) (ψ : 𝓢(ℝ, ℂ)) (Y v : ℕ)
    (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0) :
    (∑ u ∈ Icc 0 Y, ψ u * actualUnitPointOnPairs A e N hN f S (u * v)) =
      ∑ p ∈ S, actualUnitLabelSchwartzPoisson A e N hN f ψ p.1 p.2 v := by
  simp only [actualUnitPointOnPairs, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun p hp ↦ actualUnitLabelSchwartzPoisson_eq A e N hN f ψ Y p.1 p.2 v hψ)

end

end Erdos287.PairPrimeMoment
