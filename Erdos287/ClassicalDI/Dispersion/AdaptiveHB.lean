import Erdos287.ClassicalDI.Dispersion.RootPairs
import Erdos287.RootDistributionReduction.ModerateTypeI.DyadicGeometry

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def gammaDyadicSigma (auxBlock mainBlock primeBlock : ℕ) : ℝ :=
  σ (dyadicLabelExponent (Erdos287.FactorableUpper.dyadicUpper primeBlock) auxBlock)
    (dyadicLabelExponent (Erdos287.FactorableUpper.dyadicUpper primeBlock) mainBlock)

def adaptiveHBPrefix (X Y q a : ℕ) (σ₀ : ℕ → ℝ) : ℂ :=
  ∑ block ∈ dyadicSlices (Ioc X Y),
    (4 * hbCongruenceBilinear (Ioc X Y) block 1 (hbGroupingSelection (σ₀ block) block 1) q a -
      6 * hbCongruenceBilinear (Ioc X Y) block 2 (hbGroupingSelection (σ₀ block) block 2) q a +
      4 * hbCongruenceBilinear (Ioc X Y) block 3 (hbGroupingSelection (σ₀ block) block 3) q a -
      hbCongruenceBilinear (Ioc X Y) block 4 (hbGroupingSelection (σ₀ block) block 4) q a)

theorem vonMangoldtProgressionPrefix_eq_adaptiveHB (X Y q a : ℕ) (σ₀ : ℕ → ℝ) :
    vonMangoldtProgressionPrefix X Y q a = adaptiveHBPrefix X Y q a σ₀ := by
  classical
  have he : vonMangoldtProgressionPrefix X Y q a =
      ∑ m ∈ Ioc X Y, (ArithmeticFunction.vonMangoldt m : ℂ) *
        (if m ≡ a [MOD q] then 1 else 0) := by
    unfold vonMangoldtProgressionPrefix
    simp only [Complex.ofReal_zero, Complex.ofReal_sum, mul_ite, mul_one, mul_zero]
  rw [he, mangoldt_dyadic_identity, adaptiveHBPrefix]
  apply sum_congr rfl
  intro block hb
  rw [dyadicFactorBlock_eq_congruence_bilinear _ _ _ (hbGroupingSelection (σ₀ block) block 1),
    dyadicFactorBlock_eq_congruence_bilinear _ _ _ (hbGroupingSelection (σ₀ block) block 2),
    dyadicFactorBlock_eq_congruence_bilinear _ _ _ (hbGroupingSelection (σ₀ block) block 3),
    dyadicFactorBlock_eq_congruence_bilinear _ _ _ (hbGroupingSelection (σ₀ block) block 4)]
  rfl

theorem divisorRootMangoldtPrefix_eq_adaptiveHB {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (L R q : ℕ)
    (d f : Fin sieveDimension → ℕ) (auxBlock mainBlock : ℕ) :
    divisorRootMangoldtPrefix A e L R q d f =
      if rootCRTCompatible A SieveModel.preCutoff (e (.inl 1)) d f q then
        adaptiveHBPrefix (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
          (SinglePrimeMoment.primeModulus A SieveModel.preCutoff (e (.inl 0))
            (addSiftingDivisor d (e (.inl 1)) q) f)
          (A.primeForm (e (.inl 0)) (rootCRTResidue A SieveModel.preCutoff (e (.inl 1)) d f q))
          (gammaDyadicSigma auxBlock mainBlock)
      else 0 := by
  unfold divisorRootMangoldtPrefix divisorRootVonMangoldtPrefix
  split_ifs
  · exact vonMangoldtProgressionPrefix_eq_adaptiveHB _ _ _ _ _
  · rfl

end

end Erdos287.ClassicalDI.Dispersion
