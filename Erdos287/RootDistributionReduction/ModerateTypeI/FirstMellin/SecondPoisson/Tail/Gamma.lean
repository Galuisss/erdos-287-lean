import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Tail.Native
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.GammaBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26 typeIFirstGammaModulus

def typeISecondGammaTailEnergy {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ) (B : ℤ)
    (D C V₀ : ℝ)
    (Vs Cs : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℕ+)
    (Ws : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℤ)
    (T : Finset (TypeIFirstGammaAux A e N hN auxBlock mainBlock)) : ℝ :=
  ∑ aux ∈ T, actualAuxiliaryRootMass A e N hN aux.val *
    ∑ a : ZMod (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux),
    ∑ b : ZMod (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux),
      ‖typeISecondNativeTailError f d R₀ H₀ ξ R H
        (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) a b B N D C V₀
        (typeISecondGammaUnit A e N hN auxBlock mainBlock aux) (Vs aux) (Cs aux) (Ws aux)‖ ^ 2

theorem typeISecondGammaTailEnergy_le {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ) (B : ℤ)
    {D C U V₀ W₀ : ℝ}
    (hD : 1 ≤ D) (hDn : D ≤ N) (hC : 1 ≤ C) (hCn : C ≤ N)
    (hU : 1 ≤ U) (hUn : U ≤ N) (hV : 1 ≤ V₀) (hVn : V₀ ≤ N)
    (hW : 1 ≤ W₀) (hWn : W₀ ≤ N)
    (Vs Cs : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℕ+)
    (Ws : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℤ)
    (T : Finset (TypeIFirstGammaAux A e N hN auxBlock mainBlock))
    (hUs : ∀ aux ∈ T, (typeISecondGammaUnit A e N hN auxBlock mainBlock aux : ℝ) ≤ 2 * U)
    (hVs : ∀ aux ∈ T, ∀ v ∈ Vs aux, (v : ℝ) ≤ 2 * V₀)
    (hWcard : ∀ aux ∈ T, ((Ws aux).card : ℝ) ≤ 2 * W₀)
    (hWs : ∀ aux ∈ T, ∀ w ∈ Ws aux, w ≠ 0) :
    typeISecondGammaTailEnergy A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H B D C V₀ Vs Cs Ws T ≤
      N ^ (-180 : ℝ) * ∑ aux ∈ T, actualAuxiliaryRootMass A e N hN aux.val *
        ∑ a : ZMod (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux),
        ∑ b : ZMod (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux),
          typeIFirstCoefficientEnergy f d R₀ H₀ ξ
            (typeIFirstOffDiagonal (typeIFirstRowCarrier R H
              (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) a b ×ˢ typeIFirstRowCarrier R H
              (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) a b) B) B := by
  classical
  unfold typeISecondGammaTailEnergy
  rw [mul_sum]
  apply sum_le_sum
  intro aux haux
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (actualAuxiliaryRootMass_nonneg A e N hN aux.val)
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  exact typeISecondNativeTailError_sq_bound_M26 hN hD hDn hC hCn hU hUn hV hVn hW hWn
    f d R₀ H₀ ξ R H _ a b B _ (hUs aux haux) (Vs aux) (Cs aux) (Ws aux)
    (hVs aux haux) (hWcard aux haux) (hWs aux haux)

end

end Erdos287.PairPrimeMoment
