import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualCommonDivisorGates
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MaskedFrequency
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FiniteReciprocal

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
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

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive
  actualPairCarrierRootWeight actualDensityWeight actualSharedCommonExpression actualSharedCommonGatedPhase

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {s : ℕ}

def actualSharedCommonReciprocalFrequency (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (mask : ℕ → ℕ → Prop) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ)) (h : ℤ) : ℂ :=
  finiteUnitCarrierReciprocalFrequency (fun i : ActualDensityRoot A e N Aux WF s ↦ actualDensityModulus i)
    (actualPairCarrierRootWeight P hN f) V β mask ψ (fun i z m n ↦ actualSharedCommonGatedPhase i z m n h) h

theorem actualSharedMaskedSquareFrequency_eq_common (mask : ℕ → ℕ → Prop) (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ i : ActualDensityRoot A e N Aux WF s, actualDensityWeight hN f i ≠ 0 → i.1.val.2.Coprime s)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (hV : ∀ m ∈ V, 0 < m)
    (β : ℕ → ℂ) (h : ℤ) :
    actualSharedMaskedSquareFrequency (A := A) (e := e) (S := Aux) (T := WF) (short := s)
      mask P hN f rPhi r hM w L R V β h =
      actualSharedCommonReciprocalFrequency (A := A) (e := e) (Aux := Aux) (WF := WF) (s := s)
        P hN f V β mask (pairProductSchwartz rPhi r hM w L R w L R) h := by
  apply finiteUnitCarrierMaskedSquareFrequency_eq_phase
    (fun i : ActualDensityRoot A e N Aux WF s ↦ actualDensityModulus i)
    actualDensityResidue (actualPairCarrierRootWeight P hN f) V β actualDensityResidue_coprime
    mask (pairProductSchwartz rPhi r hM w L R w L R)
    (fun i z m n ↦ actualSharedCommonGatedPhase i z m n h) h
  intro i z m hm n hn
  exact actualSharedWeightedPhase_eq_common P hN f hf i z m n (hV m hm) h

theorem actualPairCarrierSquareFrequency_coprimeWF_common (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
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

end Erdos287.PairPrimeMoment
