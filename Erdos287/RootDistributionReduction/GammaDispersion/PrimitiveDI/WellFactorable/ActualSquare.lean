import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualDilation
import Erdos287.RootDistributionReduction.GammaDispersion.Frequencies

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualSharedDilatedPhase (i z : ActualDensityRoot A e N S T short) (m n : ℕ) (h : ℤ) : ℂ :=
  if m.Coprime (actualDensityModulus i) ∧ n.Coprime (actualDensityModulus z) then
    if hc : longInverseResidue (actualDensityModulus i) (actualDensityResidue i) m ≡
      longInverseResidue (actualDensityModulus z) (actualDensityResidue z) n
        [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus z)] then
      actualSharedRootAddChar i z m n hc h
    else 0
  else 0

theorem actualSharedDilatedPhase_eq (i z : ActualDensityRoot A e N S T short) (m n : ℕ) (h : ℤ) :
    pairedCRTPhase (actualDensityModulus i) (actualDensityModulus z)
      (actualDensityResidue i) (actualDensityResidue z) m n h = actualSharedDilatedPhase i z m n h := by
  unfold actualSharedDilatedPhase
  split_ifs with hunits hc
  · exact actualSharedRootPhase_dilation i z m n hunits.1 hunits.2 hc h
  · simp only [pairedCRTPhase, ite_eq_left hunits, dite_eq_right hc]
  · simp only [pairedCRTPhase, ite_eq_right hunits]

def actualSharedWFSquareFrequency (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) : ℂ :=
  ∑ i : ActualDensityRoot A e N S T short, ∑ z : ActualDensityRoot A e N S T short,
    actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z) *
      ∑ m ∈ V, ∑ n ∈ V, β m * star (β n) *
        ((Nat.lcm (actualDensityModulus i) (actualDensityModulus z) : ℂ)⁻¹ *
          (𝓕 (pairProductSchwartz rPhi r hM w L R w L R m n))
            ((h : ℝ) / (Nat.lcm (actualDensityModulus i) (actualDensityModulus z) : ℝ)) *
          actualSharedDilatedPhase i z m n h)

theorem actualPairCarrierSquareFrequency_eq_sharedWF (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) :
    actualPairCarrierTermFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      (true, true) P hN f rPhi r hM w L R V β h =
        actualSharedWFSquareFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
          P hN f rPhi r hM w L R V β h := by
  unfold actualPairCarrierTermFrequency actualSharedWFSquareFrequency
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  congr 1
  unfold productWindowPairTermFrequency
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  rw [pairSquareFrequency_eq_crt _ _ _ _ _ _ _ (actualDensityResidue_coprime i)
    (actualDensityResidue_coprime z), actualSharedDilatedPhase_eq]

end

end Erdos287.PairPrimeMoment
