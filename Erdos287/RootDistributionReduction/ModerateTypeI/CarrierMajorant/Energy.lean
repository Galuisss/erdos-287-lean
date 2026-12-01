import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.DyadicRows

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26 DICutoff.order

def actualCompleteModuliSquare {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (aux c d : ℕ) (T V : Finset ℕ) (β : ℕ → ℕ → ℂ) : ℝ :=
  ∑ s ∈ Icc 0 ⌈5 * (2 : ℝ) ^ d⌉₊, DICutoff.phi DICutoff.order ((s : ℝ) / (2 : ℝ) ^ d) *
    smoothRowSquare ((2 : ℝ) ^ c) (fun u ↦
      actualAuxUnitShortRow A e N hN (coprimeWFFactor f s) {aux} T V (β u) s u)

def actualBeyondBVBlockEnergy {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (aux c d : ℕ) (T V : Finset ℕ) (β : ℕ → ℕ → ℂ) : ℝ :=
  ∑ m : ZMod (carrierFourierModulus N), carrierFourierWeight N m *
    actualCompleteModuliSquare A e N hN (additiveWFTwist f m) aux c d T V β

theorem actualCompleteModuliSquare_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (aux c d : ℕ) (T V : Finset ℕ) (β : ℕ → ℕ → ℂ) :
    0 ≤ actualCompleteModuliSquare A e N hN f aux c d T V β := by
  apply sum_nonneg
  intro s hs
  exact mul_nonneg (DICutoff.phi_bounds _ _).1 (smoothRowSquare_nonneg _ _)

theorem actualBeyondBVBlockEnergy_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (aux c d : ℕ) (T V : Finset ℕ) (β : ℕ → ℕ → ℂ) :
    0 ≤ actualBeyondBVBlockEnergy A e N hN f aux c d T V β := by
  apply sum_nonneg
  intro m hm
  exact mul_nonneg (carrierFourierWeight_nonneg _ _) (actualCompleteModuliSquare_nonneg A e N hN _ aux c d T V β)

theorem actualCompleteModuliSquare_eq_complete_pairs {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (aux c d : ℕ) (T V : Finset ℕ) (hT : ∀ r ∈ T, 0 < r)
    (β : ℕ → ℕ → ℂ) :
    (actualCompleteModuliSquare A e N hN f aux c d T V β : ℂ) =
      ∑ r₁ ∈ T, ∑ r₂ ∈ T,
        if actualPoissonLabelGood A e N 1 aux r₁ ∧ actualPoissonLabelGood A e N 1 aux r₂ then
          ∑ s ∈ (Icc 1 ⌈5 * (2 : ℝ) ^ d⌉₊).filter
              (fun s ↦ s.Coprime (unitCarrierCoprimeLevel A e aux r₁ r₂)),
            (DICutoff.phi DICutoff.order ((s : ℝ) / (2 : ℝ) ^ d) : ℂ) *
              actualUnitMovingPairCutoff A e N hN f s aux r₁ r₂ ((2 : ℝ) ^ c) V β else 0 := by
  classical
  unfold actualCompleteModuliSquare
  rw [complex_finset_sum]
  simp only [Complex.ofReal_mul]
  have htrim : (∑ s ∈ Icc 0 ⌈5 * (2 : ℝ) ^ d⌉₊,
      (DICutoff.phi DICutoff.order ((s : ℝ) / (2 : ℝ) ^ d) : ℂ) *
        (smoothRowSquare ((2 : ℝ) ^ c) (fun u ↦
          actualAuxUnitShortRow A e N hN (coprimeWFFactor f s) {aux} T V (β u) s u) : ℂ)) =
      ∑ s ∈ Icc 1 ⌈5 * (2 : ℝ) ^ d⌉₊,
        (DICutoff.phi DICutoff.order ((s : ℝ) / (2 : ℝ) ^ d) : ℂ) *
          (smoothRowSquare ((2 : ℝ) ^ c) (fun u ↦
            actualAuxUnitShortRow A e N hN (coprimeWFFactor f s) {aux} T V (β u) s u) : ℂ) := by
    symm
    apply sum_subset
    · intro s hs
      exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hs).2⟩
    · intro s hs hn
      have hz : s = 0 := by
        have hh := mem_Icc.mp hs
        have hn' : ¬(1 ≤ s ∧ s ≤ ⌈5 * (2 : ℝ) ^ d⌉₊) := fun h ↦ hn (mem_Icc.mpr h)
        omega
      subst s
      rw [Nat.cast_zero, zero_div, DICutoff.phi_eq_zero_left (by norm_num), Complex.ofReal_zero, zero_mul]
  rw [htrim]
  exact actualAuxUnitMovingSquares_complete_c A e N hN f aux (Icc 1 ⌈5 * (2 : ℝ) ^ d⌉₊) T V
    (fun s ↦ (DICutoff.phi DICutoff.order ((s : ℝ) / (2 : ℝ) ^ d) : ℂ))
    (fun s hs ↦ (mem_Icc.mp hs).1) hT β ((2 : ℝ) ^ c)

end

end Erdos287.PairPrimeMoment
