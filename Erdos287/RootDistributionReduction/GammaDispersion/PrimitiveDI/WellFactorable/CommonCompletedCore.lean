import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonCompletedProfile

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Set SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order
  actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  actualDensityResidue actualDensityModulus zeroModeFixedModulus actualDensityWeight actualPairCarrierRootWeight
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedExpandedClassPeriod actualSharedStaticPeriod actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase
  actualSharedExpandedClassRow

set_option maxHeartbeats 40000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedBeyondBVCompletedCore
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (mainBlock S : ℕ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ)
    (qF : ℕ) [NeZero qF] (i z : ActualDensityRoot A e N Aux WF 1) (d dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (sign : ℤ) (r : ℕ) (M T Cmin Cmax C : ℝ)
    {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (p : ℝ × ℝ) (x y : ℝ) : ℂ :=
  let I := actualSharedBeyondBVClassInterval hN mainBlock S m t i z
  let Ng := Ns.filter (fun k : ℕ ↦ (I.1 ≤ (k : ℤ) ∧ (k : ℤ) < I.2) ∧ k ≡ m [MOD t])
  if d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i) then
    (typeIISharedTranslatedOuterAmplitude (typeILogWindowSchwartz r hw hL hR)
      (typeILogWindowSchwartz r hw hL hR)
      ((actualSharedIntegerMain A e : ℝ) / ((A.primeSlopes (e (.inl 1)) : ℝ) * ((d : ℝ) * M) * m))
      ((d : ℝ) * M) T Cmin Cmax ((d : ℝ) * C) t m p x y *
      mellinTwistedCoefficient p.1 (fun k : ℕ ↦ β (d * k)) m) *
    ∑ ξ : ZMod qF, typeIISharedIntervalCoefficient qF I.1 I.2 ξ *
      actualSharedExpandedClassRow Ng Hs Ns Hs i z dL dR m t ℓ sign (fun k : ℕ ↦ (m - k) / t)
        (sharedShortIntervalTwist qF ξ (fun k : ℕ ↦ star (β (d * k))))
        (-2 * Real.pi * p.2) ((sign : ℝ) * x) (x * y)
  else 0

theorem actualSharedBeyondBVProfileRowIntegrand_weight_core
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ)
    (qF : ℕ) [NeZero qF] (hNs : ∀ k ∈ Ns, k < qF)
    (i z : ActualDensityRoot A e N Aux WF 1) (d dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (hd : 0 < d) (ht : 0 < t) (hS : 0 < S)
    (sign : ℤ) (r : ℕ) {M T Cmin Cmax C w L R : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ (d : ℝ) * C) (hCC : (d : ℝ) * C ≤ Cmax)
    (htT : T ≤ |(t : ℝ)|) (htt : |(t : ℝ)| ≤ 2 * T)
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (p : ℝ × ℝ) (x y : ℝ) :
    actualSharedBeyondBVProfileRowIntegrand hN mainBlock S f β Ns Hs i z d dL dR m t ℓ sign DICutoff.order r M C hw hL hR
      (p, (x, y)) =
      (actualDensityWeight hN f i * star (actualDensityWeight hN f z)) *
        (typeIISharedProfileWeight (typeILogWindowSchwartz r hw hL hR)
          (typeILogWindowSchwartz r hw hL hR) ((d : ℝ) * M) T Cmin Cmax p y : ℂ) *
        actualSharedBeyondBVCompletedCore hN mainBlock S β Ns Hs qF i z d dL dR m t ℓ sign r M T Cmin Cmax C
          hw hL hR p x y := by
  rw [actualSharedBeyondBVProfileRowIntegrand_completed hN mainBlock S f β Ns Hs qF hNs i z
    d dL dR m t ℓ hd ht hS sign r hM hT hCmin hC hCC htT htt hw hL hR p x y]
  unfold actualSharedBeyondBVCompletedCore
  simp only [mul_ite, mul_zero]
  apply ite_congr rfl
  · intro hdK
    ring
  · intro hdK
    rfl

end
end Erdos287.PairPrimeMoment
