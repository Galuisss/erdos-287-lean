import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Tail.Gamma

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26 typeIFirstGammaModulus

theorem typeISecondGammaTailEnergy_small_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (f : ArithmeticFunction ℂ) (hf : ∀ m, ‖f m‖ ≤ (m.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (R H : Finset ℕ) (R₀ H₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hH₀ : 0 < H₀) (d : ℕ) (hd : 0 < d) (B : ℤ) (ξ : ℝ)
    {D C U V₀ W₀ : ℝ}
    (hD : 1 ≤ D) (hDn : D ≤ N) (hC : 1 ≤ C) (hCn : C ≤ N)
    (hU : 1 ≤ U) (hUn : U ≤ N) (hV : 1 ≤ V₀) (hVn : V₀ ≤ N)
    (hW : 1 ≤ W₀) (hWn : W₀ ≤ N)
    (Vs Cs : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℕ+)
    (Ws : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℤ)
    (hUs : ∀ aux ∈ typeIFirstGammaSmallAux A e N hN auxBlock mainBlock H₀,
      (typeISecondGammaUnit A e N hN auxBlock mainBlock aux : ℝ) ≤ 2 * U)
    (hVs : ∀ aux ∈ typeIFirstGammaSmallAux A e N hN auxBlock mainBlock H₀,
      ∀ v ∈ Vs aux, (v : ℝ) ≤ 2 * V₀)
    (hWcard : ∀ aux ∈ typeIFirstGammaSmallAux A e N hN auxBlock mainBlock H₀,
      ((Ws aux).card : ℝ) ≤ 2 * W₀)
    (hWs : ∀ aux ∈ typeIFirstGammaSmallAux A e N hN auxBlock mainBlock H₀,
      ∀ w ∈ Ws aux, w ≠ 0)
    (hFR : ∀ aux ∈ typeIFirstGammaSmallAux A e N hN auxBlock mainBlock H₀,
      typeIFirstGammaModulus A e N hN auxBlock mainBlock aux ≤ R₀)
    (hmodN : ∀ (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock) a b p,
      p ∈ typeIFirstRowCarrier R H (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) a b ×ˢ
        typeIFirstRowCarrier R H (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) a b →
      (typeIFirstNativeModulus d p : ℝ) ≤ N ^ (3 : ℕ)) :
    typeISecondGammaTailEnergy A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H B D C V₀ Vs Cs Ws
      (typeIFirstGammaSmallAux A e N hN auxBlock mainBlock H₀) ≤
      N ^ (-180 : ℝ) * (2 * N ^ (6 / (10 : ℝ) ^ 18) * (R₀ : ℝ) ^ 2 * H₀ / gammaAuxModulus A e 1) := by
  apply (typeISecondGammaTailEnergy_le A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H B
    hD hDn hC hCn hU hUn hV hVn hW hWn Vs Cs Ws _ hUs hVs hWcard hWs).trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _)
  exact typeIFirstGammaEnergy_small_dyadic_M26 A e N hN auxBlock mainBlock f hf R H R₀ H₀
    hR hH hH₀ d hd B ξ (fun aux a b ↦ typeIFirstRowCarrier R H
      (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) a b ×ˢ typeIFirstRowCarrier R H
      (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) a b)
    (fun _ _ _ ↦ Subset.rfl) hFR hmodN

theorem typeISecondGammaTailEnergy_large_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (f : ArithmeticFunction ℂ) (hf : ∀ m, ‖f m‖ ≤ (m.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (R H : Finset ℕ) (R₀ H₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (d : ℕ) (hd : 0 < d) (B : ℤ) (hB : B ≠ 0) (ξ : ℝ)
    {D C U V₀ W₀ : ℝ}
    (hD : 1 ≤ D) (hDn : D ≤ N) (hC : 1 ≤ C) (hCn : C ≤ N)
    (hU : 1 ≤ U) (hUn : U ≤ N) (hV : 1 ≤ V₀) (hVn : V₀ ≤ N)
    (hW : 1 ≤ W₀) (hWn : W₀ ≤ N)
    (Vs Cs : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℕ+)
    (Ws : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℤ)
    (hUs : ∀ aux ∈ typeIFirstGammaLargeAux A e N hN auxBlock mainBlock H₀,
      (typeISecondGammaUnit A e N hN auxBlock mainBlock aux : ℝ) ≤ 2 * U)
    (hVs : ∀ aux ∈ typeIFirstGammaLargeAux A e N hN auxBlock mainBlock H₀,
      ∀ v ∈ Vs aux, (v : ℝ) ≤ 2 * V₀)
    (hWcard : ∀ aux ∈ typeIFirstGammaLargeAux A e N hN auxBlock mainBlock H₀,
      ((Ws aux).card : ℝ) ≤ 2 * W₀)
    (hWs : ∀ aux ∈ typeIFirstGammaLargeAux A e N hN auxBlock mainBlock H₀,
      ∀ w ∈ Ws aux, w ≠ 0)
    (hFR : ∀ aux ∈ typeIFirstGammaLargeAux A e N hN auxBlock mainBlock H₀,
      typeIFirstGammaModulus A e N hN auxBlock mainBlock aux ≤ R₀)
    (hmodN : ∀ (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock) a b p,
      p ∈ typeIFirstRowCarrier R H (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) a b ×ˢ
        typeIFirstRowCarrier R H (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) a b →
      (typeIFirstNativeModulus d p : ℝ) ≤ N ^ (3 : ℕ))
    (hrN : ∀ r ∈ R, (r : ℝ) ≤ N ^ (3 : ℕ)) :
    typeISecondGammaTailEnergy A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H B D C V₀ Vs Cs Ws
      (typeIFirstGammaLargeAux A e N hN auxBlock mainBlock H₀) ≤
      N ^ (-180 : ℝ) *
        (4 * N ^ (6 / (10 : ℝ) ^ 18) * (R₀ : ℝ) ^ 2 * H₀ ^ 2 /
          ((gammaAuxModulus A e 1 : ℝ) ^ 2 * (2 : ℝ) ^ auxBlock) +
        4 * N ^ (7 / (10 : ℝ) ^ 18) * R₀ * (H₀ : ℝ) ^ 3 / gammaAuxModulus A e 1) := by
  apply (typeISecondGammaTailEnergy_le A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H B
    hD hDn hC hCn hU hUn hV hVn hW hWn Vs Cs Ws _ hUs hVs hWcard hWs).trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _)
  exact typeIFirstGammaEnergy_large_dyadic_M26 A e N hN auxBlock mainBlock f hf R H R₀ H₀
    hR hH d hd B hB ξ (fun aux a b ↦ typeIFirstRowCarrier R H
      (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) a b ×ˢ typeIFirstRowCarrier R H
      (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) a b)
    (fun _ _ _ ↦ Subset.rfl) hFR hmodN hrN

end

end Erdos287.PairPrimeMoment
