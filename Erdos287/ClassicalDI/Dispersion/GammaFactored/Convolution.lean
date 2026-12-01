import Erdos287.ClassicalDI.Dispersion.GammaFactored.Core
import Erdos287.ClassicalDI.Dispersion.GammaLinearity
import Erdos287.RootDistributionReduction.SquarefreeFusion

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored

noncomputable section

open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment Erdos287.FactorableUpper

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem gammaDyadicUnitHBBox_eq_weighted_squarefree {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (σ₀ : ℝ)
    (auxBlock mainBlock block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    gammaDyadicUnitHBBox A e N hN f σ₀ auxBlock mainBlock block j box X Y =
      weightedRemainder ((dyadicSlice (largeGammaCarrier N) mainBlock).filter Squarefree)
        (fun q => ∑ aux ∈ dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N
          (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock,
            actualRootHBKernel A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
              q aux σ₀ block j box X Y) f := by
  classical
  unfold gammaDyadicUnitHBBox weightedRemainder
  simp only [actualUnitRootHBBox_eq_factor]
  rw [sum_comm, sum_filter]
  apply sum_congr rfl
  intro q hq
  by_cases hs : Squarefree q
  · simp only [squarefreeArithmeticFactor_apply, hs, ite_true, mul_sum]
  · simp only [squarefreeArithmeticFactor_apply, hs, ite_false, zero_mul, sum_const_zero]

theorem gammaDyadicUnitHBBox_convolution_coprime {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ) (σ₀ : ℝ)
    (auxBlock mainBlock block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    gammaDyadicUnitHBBox A e N hN (f * g) σ₀ auxBlock mainBlock block j box X Y =
      ∑ p ∈ productPairDomain (dyadicSlice (largeGammaCarrier N) mainBlock), if p.1.Coprime p.2 then
        squarefreeArithmeticFactor f p.1 * squarefreeArithmeticFactor g p.2 *
          ∑ aux ∈ dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N
            (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock,
            actualRootHBKernel A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
              (p.1 * p.2) aux σ₀ block j box X Y else 0 := by
  rw [gammaDyadicUnitHBBox_eq_weighted_squarefree, weightedRemainder_squarefree_convolution]

theorem actualTypeILabelRow_eq_split_kernel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (short aux r : ℕ) (σ₀ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ)
    (hzero : hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ₀ block j box) 1 = 0) :
    TypeI.actualTypeILabelRow A e N hN f short aux r (Icc 1 Y)
      (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ₀ block j box) v : ℂ))
      σ₀ block j box 1 Y (hbWindowLower X block) (hbWindowUpper Y block) =
      squarefreeArithmeticFactor f r * actualRootHBKernel A e N hN (r * short) aux σ₀ block j box X Y := by
  classical
  have hgood : poissonLabelGood A e N 1 aux (r * short) ↔ poissonLabelGood A e N short aux r := by
    simp only [poissonLabelGood, mul_one]
  by_cases h : poissonLabelGood A e N short aux r
  · have h' := hgood.mpr h
    unfold TypeI.actualTypeILabelRow actualRootHBKernel
    rw [dite_eq_left h, dite_eq_left h']
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) * (modulus A * aux * (r * short))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A preCutoff e
      (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    let C : ℕ → ℂ := fun a =>
      (retainedRootCoefficient A preCutoff e (SieveModel.markedCoefficients e N hN) aux a h.2.1 : ℂ)
    let c : ℕ → ℕ := fun a => canonicalPrimeResidue A preCutoff e aux (r * short) a h.2.1
      (by simpa only [SieveModel.modulus] using h.2.2.2.2.1)
    have he := hbUnitCenteredRootBox_eq_row (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux r h.2.1)
      Q c σ₀ block j box X Y hzero
    calc
      _ = hbUnitCenteredRootBox (retainedAuxiliaryRoots A e aux)
          (retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux r h.2.1)
          Q c σ₀ block j box X Y := he.symm
      _ = _ := by
        have hw : retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux r h.2.1 =
            fun a => squarefreeArithmeticFactor f r * C a := by funext a; exact mul_comm _ _
        rw [hw]
        exact hbUnitCenteredRootBox_const_mul _ C Q c σ₀ block j box X Y (squarefreeArithmeticFactor f r)
  · have h' : ¬poissonLabelGood A e N 1 aux (r * short) := fun hh => h (hgood.mp hh)
    simp only [TypeI.actualTypeILabelRow, actualRootHBKernel, dite_eq_right h, dite_eq_right h', mul_zero]

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
