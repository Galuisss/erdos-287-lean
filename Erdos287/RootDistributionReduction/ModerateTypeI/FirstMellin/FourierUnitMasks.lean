import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.UnitMasks
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Source

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

 theorem typeIFirstPrincipalFourierRow_coprime_filter (f : ArithmeticFunction ℂ) (d c u n : ℕ)
    (A : ℤ) (R₀ H₀ C₀ τ a : ℝ) (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) :
    typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a
      (R.filter (fun r ↦ u.Coprime (d ^ 2 * r * c))) H F α β c A (u * n) =
      typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a R H F α β c A (u * n) := by
  exact typeIFirstPrincipalCarrier_coprime_filter d c u n A R H F α β
    (fun p : ℕ × ℕ ↦ squarefreeArithmeticFactor f (d * p.1) * ((R₀ / (p.1 : ℝ) : ℝ) : ℂ) *
      (𝓕 (twistedSchwartzPhi DICutoff.order τ))
        (a * ((p.2 : ℝ) / H₀) / (((p.1 : ℝ) / R₀) * ((c : ℝ) / C₀))))

attribute [local irreducible] sieveDimension M26 DICutoff.order typeIFirstGammaModulus gammaBeyondBVAuxCarrier

 theorem typeISecondGammaUnit_eq_canonical {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock : ℕ) (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock) :
    (typeISecondGammaUnit A e N hN auxBlock mainBlock aux : ℕ) =
      A.primeSlopes (e (.inl 1)) *
        (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux.val) := by
  rfl

 theorem typeIFirstPrincipalFourierRow_actualGood_filter {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock : ℕ) (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock)
    (f : ArithmeticFunction ℂ) (d c n₀ : ℕ) (hd : 0 < d) (hc : 0 < c)
    (B : ℤ) (R₀ H₀ C₀ τ a : ℝ) (R H : Finset ℕ) (hR : ∀ r ∈ R, 0 < r)
    (F : ℕ) [NeZero F] (α β : ZMod F) :
    typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a
      (R.filter (fun r ↦ actualPoissonLabelGood A e N (d * c) aux.val (d * r))) H F α β c B
        ((typeISecondGammaUnit A e N hN auxBlock mainBlock aux : ℕ) * n₀) =
      typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a R H F α β c B
        ((typeISecondGammaUnit A e N hN auxBlock mainBlock aux : ℕ) * n₀) := by
  classical
  have he : R.filter (fun r ↦ actualPoissonLabelGood A e N (d * c) aux.val (d * r)) =
      R.filter (fun r ↦ (typeISecondGammaUnit A e N hN auxBlock mainBlock aux : ℕ).Coprime
        (d ^ 2 * r * c)) := by
    ext r
    simp only [mem_filter]
    exact and_congr_right fun hr ↦ actualPoissonScaledLabel_second_iff A e N hN auxBlock mainBlock aux d c r hd hc (hR r hr)
  rw [he]
  exact typeIFirstPrincipalFourierRow_coprime_filter f d c _ n₀ B R₀ H₀ C₀ τ a R H F α β

end

end Erdos287.PairPrimeMoment
