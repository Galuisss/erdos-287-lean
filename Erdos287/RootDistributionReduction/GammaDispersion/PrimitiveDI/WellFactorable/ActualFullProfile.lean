import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FullProfile
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticPhase

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedBaseModulus
  actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase actualSharedStaticPeriod
  preSieveModulus preSieveCutoff zeroModeFixedModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ}

theorem actualSharedStaticPeriod_pos (i z : ActualDensityRoot A e N S T 1) {s : ℕ} (hs : 0 < s) :
    0 < actualSharedStaticPeriod i z s := by
  rw [actualSharedStaticPeriod, actualSharedPrimitive_factor i z, actualSharedPrimitive_factor z i]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (actualSharedBaseModulus_pos i z)
    (Nat.mul_pos (actualSharedAuxPrimitive_pos i z) (actualSharedLongPrimitive_pos i z)))
    (Nat.mul_pos (actualSharedAuxPrimitive_pos z i) (actualSharedLongPrimitive_pos z i))) hs

theorem actualSharedStaticDilatedPeriod (i z : ActualDensityRoot A e N S T 1) (s : ℕ) :
    actualSharedFixedModulus i z *
      (actualSharedAuxPrimitive i z * actualSharedLongPrimitive i z) *
      (actualSharedAuxPrimitive z i * actualSharedLongPrimitive z i) * s =
        A.primeSlopes (e (.inl 1)) * actualSharedStaticPeriod i z s := by
  rw [actualSharedStaticPeriod, actualSharedPrimitive_factor i z, actualSharedPrimitive_factor z i]
  unfold actualSharedFixedModulus actualSharedBaseModulus
  ring

def actualSharedStaticProfileIntegrand (i z : ActualDensityRoot A e N S T 1)
    (s m n t : ℕ) (hm : 0 < m) (h : ℤ) (rPhi r : ℕ) (M C : ℝ)
    {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (β γ : ℕ → ℂ) (p : ℝ × ℝ) (x v : ℝ) : ℂ := by
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  exact (typeIISharedTranslatedMellinKernel rPhi (typeILogWindowSchwartz r hw hL hR)
    (typeILogWindowSchwartz r hw hL hR)
    ((actualSharedIntegerMain A e : ℝ) / ((A.primeSlopes (e (.inl 1)) : ℝ) * M * m)) M (M * t / C)
    ((m : ℝ) - n) h p x v * maskedMellinMatrix (fun _ _ ↦ True) β γ p.1 p.2 m n) *
    Kloosterman.reciprocalPhase ((actualSharedAuxPrimitive z i * actualSharedLongPrimitive z i) * m)
      (h * actualSharedIntegerMain A e * t)
      (((actualSharedFixedModulus i z *
        (actualSharedAuxPrimitive i z * actualSharedLongPrimitive i z) * n : ℕ) :
          ZMod ((actualSharedAuxPrimitive z i * actualSharedLongPrimitive z i) * m))) *
    sharedWFRootCorrection (actualSharedFixedModulus i z) (actualSharedAuxPrimitive i z)
      (actualSharedAuxPrimitive z i) (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) m
      (actualSharedIntegerMain A e) (actualSharedIntegerAux i) (actualSharedIntegerAux z)
      (actualSharedIntegerBase i z m) h s n

theorem actualSharedStaticExpression_pairProduct_profile (i z : ActualDensityRoot A e N S T 1)
    (s m n t : ℕ) (hs : 0 < s) (hm : 0 < m) (hn : 0 < n) (ht : 0 < t)
    (h : ℤ) (rPhi r : ℕ) {M w L R C U : ℝ}
    (hM : 0 < M) (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (hC : 0 < C)
    (hδ : |(actualSharedIntegerMain A e : ℝ) / ((A.primeSlopes (e (.inl 1)) : ℝ) * M * m)| ≤ 1 / 4)
    (hU : 6 * M / (C * s) ≤ U) (hqs : (actualSharedStaticPeriod i z s : ℝ) = C * s)
    (hgap : (m : ℝ) - n = (t : ℝ) * s) (β γ : ℕ → ℂ) :
    β m * star (γ n) * (actualSharedStaticPeriod i z s : ℂ)⁻¹ *
      (𝓕 (pairProductSchwartz rPhi r hM w L R w L R m n))
        ((h : ℝ) / (actualSharedStaticPeriod i z s : ℝ)) *
      actualSharedStaticExpression i z s m n hm t h =
      ∫ p : ℝ × ℝ, (∫ x in Ioc 0 U, ∫ v : ℝ,
        actualSharedStaticProfileIntegrand i z s m n t hm h rPhi r M C hw hL hR β γ p x v)
        ∂(volume.prod volume) := by
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  exact sharedWF_pairProduct_full_profile (actualSharedFixedModulus i z) (actualSharedAuxPrimitive i z)
    (actualSharedAuxPrimitive z i) (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) s m n
    (A.primeSlopes (e (.inl 1))) (actualSharedStaticPeriod i z s) t
    (A.primeSlopes_pos _) (actualSharedStaticPeriod_pos i z hs) hs ht (actualSharedStaticDilatedPeriod i z s)
    (actualSharedIntegerMain A e) (actualSharedIntegerAux i) (actualSharedIntegerAux z) (actualSharedIntegerBase i z m) h
    rPhi r hM hw hL hR hC hδ hU hqs hn hgap β γ

end

end Erdos287.PairPrimeMoment
