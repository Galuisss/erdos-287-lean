import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SignedAtomModel
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ActualCanonicalAtom
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.CoprimeGeometry
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.CanonicalRootScaled

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order preSieveModulus preSieveCutoff
  retainedRootCoefficient retainedAuxiliaryRoots typeIFirstPrincipalPhase typeIFirstOuterClassPhase

 theorem actualFirstFourierAtom_scaled_good {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock aux : ℕ) (ha : aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock)
    [NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux)]
    (f : ArithmeticFunction ℂ) (d c v r h : ℕ) (hd : 0 < d) (hc : 0 < c) (hr : 0 < r)
    (hg : actualPoissonLabelGood A e N (d * c) aux (d * r))
    (ε : ℤ) (M τ R₀ H₀ C₀ : ℝ) (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) (hC₀ : 0 < C₀) :
    let F := A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux
    actualFirstFourierAtom A e N hN f DICutoff.order M τ (d * c) aux (d * r) v (ε * h) =
      if v.Coprime F then
        ((M / ((F : ℝ) * d ^ 2 * R₀ * c) : ℝ) : ℂ) *
          actualFirstFourierRootAtom A e N hN auxBlock mainBlock aux ha f d c v r h ε R₀ H₀ C₀ τ
            ((ε : ℝ) * M * H₀ / ((F : ℝ) * d ^ 2 * R₀ * C₀))
      else 0 := by
  classical
  intro F
  letI : NeZero ((d * r) * (d * c)) := ⟨(by positivity : 0 < (d * r) * (d * c)).ne'⟩
  have he : (d * r) * (d * c) = d ^ 2 * r * c := by ring
  have hm : (d ^ 2 * r * c).Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) := by
    simpa only [he] using hg.2.2.2.2.1
  have hs : (A.primeSlopes (e (.inl 1))).Coprime (d ^ 2 * r * c) := by
    simpa only [he] using hg.2.2.2.2.2
  have hf : (d ^ 2 * r * c).Coprime F := by
    have hmain := actualPoissonLabelGood_main_coprime_typeIFirstLevel A e N (d * c) aux (d * r) hg
    have hdiv : F ∣ typeIFirstNativeFixedLevel A e aux := by
      refine ⟨A.primeSlopes (e (.inl 1)), ?_⟩
      unfold typeIFirstNativeFixedLevel F
      ring
    simpa only [he] using hmain.of_dvd_right hdiv
  rw [actualFirstFourierAtom_eq_canonical A e N hN f DICutoff.order M τ (d * c) aux (d * r) v (ε * h) hg]
  unfold actualFirstFourierRootAtom
  dsimp only
  have hcop := hg.2.1
  have hmain := hg.2.2.2.2.1
  with_reducible
    exact typeIFirstCanonicalRoot_scaled A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN))
      f aux d c r h v hd hc hr hcop hmain hs hf M τ R₀ H₀ C₀ hR₀ hH₀ hC₀ ε

end

end Erdos287.PairPrimeMoment
