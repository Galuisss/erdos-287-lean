import Erdos287.ClassicalDI.SieveModel.Distribution
import Erdos287.RootDistributionReduction.HBRootBilinear
import Erdos287.RootDistributionReduction.DivisorTests

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset MaynardSieve SieveModel

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- Every original joint divisor-pair condition and the true first prime indicator. -/
def divisorRootCount {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (L R q : ℕ)
    (d f : Fin sieveDimension → ℕ) : ℝ :=
  pairSum A.primeSlopes (Ioc L R)
    (fun r => r ≡ 0 [MOD modulus A] ∧ q ∣ A.primeForm (e (.inl 1)) r)
    (A.primeIndicator (e (.inl 0))) d f

theorem divisibilityMass_eq_divisorPairs {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (L R q : ℕ) :
    divisibilityMass A e N hN L R q =
      ∑ d ∈ (jointSmallCoefficients A e N hN).support,
        ∑ f ∈ (jointSmallCoefficients A e N hN).support,
          jointSmallCoefficients A e N hN d * jointSmallCoefficients A e N hN f *
            divisorRootCount A e L R q d f := by
  classical
  have he := sum_squareWeight A.primeSlopes (jointSmallCoefficients A e N hN) (Ioc L R)
    (fun r => r ≡ 0 [MOD modulus A] ∧ q ∣ A.primeForm (e (.inl 1)) r)
    (A.primeIndicator (e (.inl 0)))
  unfold divisorRootCount
  rw [← he]
  unfold divisibilityMass
  apply sum_congr rfl
  intro r _
  unfold sourceWeight IntegerTemplate.maynardWeight
  by_cases hw : r ≡ 0 [MOD modulus A] <;>
    by_cases hq : q ∣ A.primeForm (e (.inl 1)) r <;> simp [hw, hq, mul_comm]

theorem rootClassRemainder_eq_divisorPairs {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (L R : ℕ)
    {q : ℕ} (hq : 0 < q) :
    rootClassRemainder A e N hN L R q =
      (∑ d ∈ (jointSmallCoefficients A e N hN).support,
        ∑ f ∈ (jointSmallCoefficients A e N hN).support,
          jointSmallCoefficients A e N hN d * jointSmallCoefficients A e N hN f *
            divisorRootCount A e L R q d f) -
      LinearSieve.primeDensity q * sourceMass A e N hN L R := by
  rw [rootClassRemainder, rootClassMass_eq_divisibilityMass A e N hN L R hq,
    divisibilityMass_eq_divisorPairs]

theorem divisorRootCount_eq_test {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (L R q : ℕ)
    (d f : Fin sieveDimension → ℕ) :
    divisorRootCount A e L R q d f =
      PairPrimeMoment.divisorRootTest A preCutoff (e (.inl 1)) (Ioc L R) q d f
        (A.primeIndicator (e (.inl 0))) := rfl

/-- The actual CRT progression for Λ before finite Abel summation. -/
def divisorRootMangoldtPrefix {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (L R q : ℕ)
    (d f : Fin sieveDimension → ℕ) : ℂ :=
  PairPrimeMoment.divisorRootVonMangoldtPrefix A preCutoff (e (.inl 0)) (e (.inl 1)) L R q d f

theorem divisorRootMangoldtPrefix_eq_HB {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (L R q : ℕ)
    (d f : Fin sieveDimension → ℕ) (σ₀ : ℝ) :
    divisorRootMangoldtPrefix A e L R q d f =
      if PairPrimeMoment.rootCRTCompatible A preCutoff (e (.inl 1)) d f q then
        ∑ block ∈ PairPrimeMoment.dyadicSlices
          (Ioc (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)),
          let s := Ioc (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
          let Q := SinglePrimeMoment.primeModulus A preCutoff (e (.inl 0))
            (PairPrimeMoment.addSiftingDivisor d (e (.inl 1)) q) f
          let a := A.primeForm (e (.inl 0))
            (PairPrimeMoment.rootCRTResidue A preCutoff (e (.inl 1)) d f q)
          4 * PairPrimeMoment.hbCongruenceBilinear s block 1 (PairPrimeMoment.hbGroupingSelection σ₀ block 1) Q a -
            6 * PairPrimeMoment.hbCongruenceBilinear s block 2 (PairPrimeMoment.hbGroupingSelection σ₀ block 2) Q a +
            4 * PairPrimeMoment.hbCongruenceBilinear s block 3 (PairPrimeMoment.hbGroupingSelection σ₀ block 3) Q a -
            PairPrimeMoment.hbCongruenceBilinear s block 4 (PairPrimeMoment.hbGroupingSelection σ₀ block 4) Q a
      else 0 :=
  PairPrimeMoment.divisorRootVonMangoldtPrefix_eq_bilinear A preCutoff (e (.inl 0)) (e (.inl 1))
    L R q d f σ₀

end

end Erdos287.ClassicalDI.Dispersion
