import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Mixed

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26
  typeIFirstGammaModulus gammaBeyondBVAuxCarrier

set_option maxHeartbeats 1000000

abbrev TypeISecondGammaClass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ) :=
  (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock) ×
    (ZMod (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) ×
      ZMod (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux))

def typeISecondGammaB {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ)
    (p : TypeISecondGammaClass A e N hN auxBlock mainBlock) (v : ℕ+) (w : ℤ) : ℂ :=
  typeIFirstNativeB f d R₀ H₀ ξ R H
    (typeIFirstGammaModulus A e N hN auxBlock mainBlock p.1) p.2.1 p.2.2
    ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))) v w

def typeISecondGammaSource {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ)
    (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ)
    (V Cs : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℕ+)
    (W : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℤ) : ℂ :=
  ∑ p : TypeISecondGammaClass A e N hN auxBlock mainBlock,
    (actualAuxiliaryRootMass A e N hN p.1.val : ℂ) *
      typeISecondSource ψ g D C (typeISecondGammaUnit A e N hN auxBlock mainBlock p.1)
        (V p.1) (W p.1) (Cs p.1) (typeISecondGammaB A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H p)

def typeISecondGammaFrequency {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ)
    (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ)
    (V Cs : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℕ+)
    (W : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℤ) (h : ℤ) : ℂ :=
  ∑ p : TypeISecondGammaClass A e N hN auxBlock mainBlock,
    (actualAuxiliaryRootMass A e N hN p.1.val : ℂ) *
      DIPoisson.blockFrequency ψ g D C {typeISecondGammaUnit A e N hN auxBlock mainBlock p.1}
        (V p.1) (W p.1) (Cs p.1)
        (fun _ v w ↦ typeISecondGammaB A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H p v w) h

theorem typeISecondGammaSource_poisson {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ)
    (ψ g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (C : ℝ)
    (V Cs : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℕ+)
    (W : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℤ) :
    typeISecondGammaSource A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H ψ g D C V Cs W =
      ∑' h : ℤ, typeISecondGammaFrequency A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H ψ g D C V Cs W h := by
  classical
  have hs (p : TypeISecondGammaClass A e N hN auxBlock mainBlock) :
      Summable (fun h : ℤ ↦ (actualAuxiliaryRootMass A e N hN p.1.val : ℂ) *
        DIPoisson.blockFrequency ψ g D C {typeISecondGammaUnit A e N hN auxBlock mainBlock p.1}
          (V p.1) (W p.1) (Cs p.1)
          (fun _ v w ↦ typeISecondGammaB A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H p v w) h) :=
    (DIPoisson.summable_norm_blockFrequency ψ g hD C
      {typeISecondGammaUnit A e N hN auxBlock mainBlock p.1}
      (V p.1) (W p.1) (Cs p.1)
      (fun _ v w ↦ typeISecondGammaB A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H p v w)).of_norm.mul_left _
  unfold typeISecondGammaSource typeISecondGammaFrequency
  rw [Summable.tsum_finsetSum (s := univ)
    (fun (p : TypeISecondGammaClass A e N hN auxBlock mainBlock) _ ↦ hs p)]
  apply sum_congr rfl
  intro p hp
  rw [tsum_mul_left, typeISecondSource_poisson ψ g hD]

theorem typeISecondGammaFrequency_mixed {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ)
    (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ)
    (V Cs : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℕ+)
    (W : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℤ) (h : ℤ) :
    typeISecondGammaFrequency A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H ψ g D C V Cs W h =
      ∑ p : TypeISecondGammaClass A e N hN auxBlock mainBlock,
        (actualAuxiliaryRootMass A e N hN p.1.val : ℂ) *
          ∑ v ∈ V p.1, ∑ w ∈ W p.1,
            typeISecondGammaB A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H p v w *
              ∑ c ∈ Cs p.1, typeISecondMixedFrequency ψ g D C
                (typeISecondGammaUnit A e N hN auxBlock mainBlock p.1) v c w h := by
  simp only [typeISecondGammaFrequency, DIPoisson.blockFrequency, DIPoisson.blockCells,
    sum_product, sum_singleton, typeISecondMixedFrequency_eq, mul_sum]

end

end Erdos287.PairPrimeMoment
