import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.ClassicalDI.SharedShort.Native.ActualScaledResidue
import Erdos287.ClassicalDI.SharedShort.Native.ActualSquare
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.WeightPhase
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.GatedPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.GatedPhase

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedDilatedRoot
  actualSharedReducedCoefficient actualSharedFrozenBaseRoot actualSharedIntegerRoot
  SharedShort.actualPairCarrierRootWeight Dispersion.actualDensityWeight actualSharedReciprocalExpression

attribute [local instance] lcmNeZero

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualSharedMaskedSquareFrequency (mask : ℕ → ℕ → Prop) (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) : ℂ :=
  ∑ i : Dispersion.ActualDensityRoot A e N S T short, ∑ z : Dispersion.ActualDensityRoot A e N S T short,
    SharedShort.actualPairCarrierRootWeight P hN f i * star (SharedShort.actualPairCarrierRootWeight P hN f z) *
      ∑ m ∈ V, ∑ n ∈ V, if mask m n then β m * star (β n) *
        pairDispersionFrequency (true, true) (pairProductSchwartz rPhi r hM w L R w L R m n)
          (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z) m n h
      else 0

def actualSharedMaskedReciprocalFrequency (mask : ℕ → ℕ → Prop) (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) : ℂ :=
  ∑ i : Dispersion.ActualDensityRoot A e N S T short, ∑ z : Dispersion.ActualDensityRoot A e N S T short,
    SharedShort.actualPairCarrierRootWeight P hN f i * star (SharedShort.actualPairCarrierRootWeight P hN f z) *
      ∑ m ∈ V, ∑ n ∈ V, if mask m n then β m * star (β n) *
        ((Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) : ℂ)⁻¹ *
          (𝓕 (pairProductSchwartz rPhi r hM w L R w L R m n))
            ((h : ℝ) / (Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) : ℝ)) *
          actualSharedReciprocalGatedPhase i z m n h)
      else 0

theorem actualPairCarrierSquareFrequency_mask_split (mask : ℕ → ℕ → Prop) (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) :
    actualPairCarrierTermFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      (true, true) P hN f rPhi r hM w L R V β h =
      actualSharedMaskedSquareFrequency (A := A) (e := e) (S := S) (T := T) (short := short) mask P hN f rPhi r hM w L R V β h +
        actualSharedMaskedSquareFrequency (A := A) (e := e) (S := S) (T := T) (short := short) (fun m n ↦ ¬mask m n) P hN f rPhi r hM w L R V β h := by
  unfold actualPairCarrierTermFrequency productWindowPairTermFrequency actualSharedMaskedSquareFrequency
  simp only [← sum_add_distrib, ← mul_add]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  congr 1
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  by_cases hmask : mask m n <;> simp only [hmask, not_true_eq_false, not_false_eq_true,
    ite_true, ite_false, add_zero, zero_add]

theorem actualSharedMaskedSquareFrequency_eq_reciprocal (mask : ℕ → ℕ → Prop) (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ i : Dispersion.ActualDensityRoot A e N S T short, Dispersion.actualDensityWeight hN f i ≠ 0 → i.1.val.2.Coprime short)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (hV : ∀ m ∈ V, 0 < m)
    (β : ℕ → ℂ) (hmask : ∀ m ∈ V, ∀ n ∈ V, mask m n → m.Coprime n) (h : ℤ) :
    actualSharedMaskedSquareFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      mask P hN f rPhi r hM w L R V β h =
        actualSharedMaskedReciprocalFrequency (A := A) (e := e) (S := S) (T := T) (short := short) mask P hN f rPhi r hM w L R V β h := by
  unfold actualSharedMaskedSquareFrequency actualSharedMaskedReciprocalFrequency
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  simp only [mul_sum]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  by_cases hg : mask m n
  · simp only [ite_eq_left hg]
    rw [pairSquareFrequency_eq_crt _ _ _ _ _ _ _ (Dispersion.actualDensityResidue_coprime i) (Dispersion.actualDensityResidue_coprime z)]
    have he := actualSharedWeightedPhase_eq_reciprocal P hN f hf i z m n (hV m hm) (hmask m hm n hn hg) h
    calc
      _ = (β m * star (β n) * ((Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) : ℂ)⁻¹ *
          (𝓕 (pairProductSchwartz rPhi r hM w L R w L R m n))
            ((h : ℝ) / (Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) : ℝ)))) *
          (SharedShort.actualPairCarrierRootWeight P hN f i * star (SharedShort.actualPairCarrierRootWeight P hN f z) *
            pairedCRTPhase (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)
              (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z) m n h) := by ring
      _ = _ := by rw [he]; ring
  · simp only [ite_eq_right hg, mul_zero]

theorem actualSharedMaskedSquareFrequency_rootShort_reciprocal (mask : ℕ → ℕ → Prop)
    (P : Finset (ℕ × ℕ)) (Q : Finset ℕ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (hV : ∀ m ∈ V, 0 < m)
    (β : ℕ → ℂ) (hmask : ∀ m ∈ V, ∀ n ∈ V, mask m n → m.Coprime n) (h : ℤ) :
    actualSharedMaskedSquareFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      mask P hN (rootShortFactor Q f short) rPhi r hM w L R V β h =
      actualSharedMaskedReciprocalFrequency (A := A) (e := e) (S := S) (T := T) (short := short) mask P hN (rootShortFactor Q f short) rPhi r hM w L R V β h :=
  actualSharedMaskedSquareFrequency_eq_reciprocal (A := A) (e := e) (S := S) (T := T) (short := short) mask P hN _
    (fun i hi ↦ actualSharedRootShortWeight_coprime Q hN f i hi) rPhi r hM w L R V hV β hmask h

end

end Erdos287.ClassicalDI.SharedShort.Native
