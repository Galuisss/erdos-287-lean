import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorData
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorSupport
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
import Erdos287.ClassicalDI.SharedShort.Native.GatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.WeightPhase
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorGates
import Erdos287.ClassicalDI.SharedShort.Native.MaskedFrequency
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualCommonDivisorGates
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MaskedFrequency
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FiniteReciprocal

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

theorem finiteUnitCarrierMaskedSquareFrequency_eq_phase
    {ι : Type*} [Fintype ι] (q : ι → ℕ) [∀ i, NeZero (q i)]
    (c : ι → ℕ) (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ)
    (hc : ∀ i, (c i).Coprime (q i)) (mask : ℕ → ℕ → Prop) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ))
    (phase : ι → ι → ℕ → ℕ → ℂ) (h : ℤ)
    (hphase : ∀ i z, ∀ m ∈ V, ∀ n ∈ V,
      C i * star (C z) * pairedCRTPhase (q i) (q z) (c i) (c z) m n h = C i * star (C z) * phase i z m n) :
    finiteUnitCarrierMaskedSquareFrequency q c C V β mask ψ h =
      finiteUnitCarrierReciprocalFrequency q C V β mask ψ phase h := by
  unfold finiteUnitCarrierMaskedSquareFrequency finiteUnitCarrierReciprocalFrequency
  simp only [mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  by_cases hg : mask m n
  · simp only [ite_eq_left hg]
    rw [pairSquareFrequency_eq_crt _ _ _ _ _ _ _ (hc i) (hc z)]
    calc
      _ = (β m * star (β n) * ((Nat.lcm (q i) (q z) : ℂ)⁻¹ *
          (𝓕 (ψ m n)) ((h : ℝ) / (Nat.lcm (q i) (q z) : ℝ)))) *
          (C i * star (C z) * pairedCRTPhase (q i) (q z) (c i) (c z) m n h) := by ring
      _ = _ := by rw [hphase i z m hm n hn]; ring
  · simp only [ite_eq_right hg, mul_zero]

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive
  SharedShort.actualPairCarrierRootWeight Dispersion.actualDensityWeight actualSharedCommonExpression actualSharedCommonGatedPhase

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {s : ℕ}

def actualSharedCommonReciprocalFrequency (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (mask : ℕ → ℕ → Prop) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ)) (h : ℤ) : ℂ :=
  finiteUnitCarrierReciprocalFrequency (fun i : Dispersion.ActualDensityRoot A e N Aux WF s ↦ Dispersion.actualDensityModulus i)
    (SharedShort.actualPairCarrierRootWeight P hN f) V β mask ψ (fun i z m n ↦ actualSharedCommonGatedPhase i z m n h) h

theorem actualSharedMaskedSquareFrequency_eq_common (mask : ℕ → ℕ → Prop) (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ i : Dispersion.ActualDensityRoot A e N Aux WF s, Dispersion.actualDensityWeight hN f i ≠ 0 → i.1.val.2.Coprime s)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (hV : ∀ m ∈ V, 0 < m)
    (β : ℕ → ℂ) (h : ℤ) :
    actualSharedMaskedSquareFrequency (A := A) (e := e) (S := Aux) (T := WF) (short := s)
      mask P hN f rPhi r hM w L R V β h =
      actualSharedCommonReciprocalFrequency (A := A) (e := e) (Aux := Aux) (WF := WF) (s := s)
        P hN f V β mask (pairProductSchwartz rPhi r hM w L R w L R) h := by
  apply finiteUnitCarrierMaskedSquareFrequency_eq_phase
    (fun i : Dispersion.ActualDensityRoot A e N Aux WF s ↦ Dispersion.actualDensityModulus i)
    Dispersion.actualDensityResidue (SharedShort.actualPairCarrierRootWeight P hN f) V β Dispersion.actualDensityResidue_coprime
    mask (pairProductSchwartz rPhi r hM w L R w L R)
    (fun i z m n ↦ actualSharedCommonGatedPhase i z m n h) h
  intro i z m hm n hn
  exact actualSharedWeightedPhase_eq_common P hN f hf i z m n (hV m hm) h

theorem actualPairCarrierSquareFrequency_coprimeWF_common (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (hV : ∀ m ∈ V, 0 < m)
    (β : ℕ → ℂ) (h : ℤ) :
    actualPairCarrierTermFrequency (A := A) (e := e) (S := Aux) (T := WF) (short := s)
      (true, true) P hN (coprimeWFFactor f s) rPhi r hM w L R V β h =
      actualSharedCommonReciprocalFrequency (A := A) (e := e) (Aux := Aux) (WF := WF) (s := s)
        P hN (coprimeWFFactor f s) V β (fun _ _ ↦ True) (pairProductSchwartz rPhi r hM w L R w L R) h := by
  calc
    _ = actualSharedMaskedSquareFrequency (A := A) (e := e) (S := Aux) (T := WF) (short := s)
        (fun _ _ ↦ True) P hN (coprimeWFFactor f s) rPhi r hM w L R V β h := by
      unfold actualPairCarrierTermFrequency productWindowPairTermFrequency actualSharedMaskedSquareFrequency
      simp only [ite_true]
    _ = _ := actualSharedMaskedSquareFrequency_eq_common (fun _ _ ↦ True) P hN (coprimeWFFactor f s)
      (fun i hi ↦ actualSharedCoprimeWeight_coprime hN f i hi) rPhi r hM w L R V hV β h

end

end Erdos287.ClassicalDI.SharedShort.Native
