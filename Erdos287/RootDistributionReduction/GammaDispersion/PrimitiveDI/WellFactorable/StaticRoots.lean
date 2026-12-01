import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualReduced
import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualCarrierRows

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualPoissonLabelGood_one_of_short (aux r : ℕ)
    (h : actualPoissonLabelGood A e N short aux r) : actualPoissonLabelGood A e N 1 aux r := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_, ?_⟩
  · simpa only [mul_one] using Nat.pos_of_mul_pos_right h.2.2.2.1
  · simpa only [mul_one] using h.2.2.2.2.1.of_dvd_left (dvd_mul_right r short)
  · simpa only [mul_one] using h.2.2.2.2.2.of_dvd_right (dvd_mul_right r short)

def actualSharedStaticRoot (i : ActualDensityRoot A e N S T short) : ActualDensityRoot A e N S T 1 := by
  refine ⟨⟨i.1.val, ?_⟩, i.2⟩
  have hp := i.1.property
  unfold actualDensityLabels at hp ⊢
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1,
    actualPoissonLabelGood_one_of_short i.1.val.1 i.1.val.2 (actualDensityLabel_good i.1)⟩

def actualSharedDynamicRoot (i : ActualDensityRoot A e N S T 1)
    (hi : actualPoissonLabelGood A e N short i.1.val.1 i.1.val.2) : ActualDensityRoot A e N S T short := by
  refine ⟨⟨i.1.val, ?_⟩, i.2⟩
  have hp := i.1.property
  unfold actualDensityLabels at hp ⊢
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1, hi⟩

def actualSharedRootEquiv (short : ℕ) : ActualDensityRoot A e N S T short ≃
    {i : ActualDensityRoot A e N S T 1 // actualPoissonLabelGood A e N short i.1.val.1 i.1.val.2} where
  toFun i := ⟨actualSharedStaticRoot i, actualDensityLabel_good i.1⟩
  invFun i := actualSharedDynamicRoot i.val i.property
  left_inv i := by cases i; rfl
  right_inv i := by cases i; rfl

theorem actualDensityWeight_dynamic (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i : ActualDensityRoot A e N S T 1)
    (hi : actualPoissonLabelGood A e N short i.1.val.1 i.1.val.2) :
    actualDensityWeight hN f (actualSharedDynamicRoot i hi) = actualDensityWeight hN f i := rfl

def actualSharedStaticPairWeight (P : Finset (ℕ × ℕ)) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short : ℕ) (i : ActualDensityRoot A e N S T 1) : ℂ :=
  if (i.1.val.2 * short, i.1.val.1) ∈ P then actualDensityWeight hN f i else 0

theorem actualPairCarrierRootWeight_dynamic (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i : ActualDensityRoot A e N S T 1)
    (hi : actualPoissonLabelGood A e N short i.1.val.1 i.1.val.2) :
    actualPairCarrierRootWeight P hN f (actualSharedDynamicRoot i hi) =
      actualSharedStaticPairWeight P hN f short i := rfl

theorem actualSharedReducedCoefficient_dynamic (i : ActualDensityRoot A e N S T 1)
    (hi : actualPoissonLabelGood A e N short i.1.val.1 i.1.val.2) :
    letI : NeZero i.1.val.2 := ⟨(Nat.pos_of_mul_pos_right (actualDensityLabel_good i.1).2.2.2.1).ne'⟩
    actualSharedReducedCoefficient (actualSharedDynamicRoot i hi) i.1.val.2 (dvd_refl _) = actualDensityResidue i := by
  simp only [actualSharedReducedCoefficient, actualDensityResidue, actualSharedDynamicRoot, mul_one]

end

end Erdos287.PairPrimeMoment
