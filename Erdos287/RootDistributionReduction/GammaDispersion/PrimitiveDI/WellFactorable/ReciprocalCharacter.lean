import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ReciprocalRoot

namespace Erdos287.PairPrimeMoment

noncomputable section

open scoped Classical

theorem sharedCRTReciprocalRoot_character (a t h : ℤ) (Δ U V s n₁ n₂ : ℕ)
    [NeZero (Δ * U * V * s)] [NeZero (V * n₁)]
    (hΔ : 0 < Δ) (hU : 0 < U) (hV : 0 < V) (hs : 0 < s) (hn₁ : 0 < n₁)
    (ht : (n₁ : ℤ) - n₂ = (s : ℤ) * t)
    (hcop : (Δ * U * n₂).Coprime (V * n₁)) :
    ZMod.stdAddChar (((h * sharedCRTReciprocalRoot a t Δ U s n₁
      ((Δ * U * n₂).gcdA (V * n₁)) : ℤ) : ZMod (Δ * U * V * s))) =
      Complex.exp (2 * Real.pi * Complex.I * ((h * a : ℤ) : ℂ) /
        (((Δ * U * V * s * n₁ : ℕ) : ℂ))) *
      Kloosterman.reciprocalPhase (V * n₁) (h * a * t) (((Δ * U * n₂ : ℕ) : ZMod (V * n₁))) := by
  have hp := sharedCRTReciprocalRoot_real_phase a t Δ U V s n₁ n₂
    ((Δ * U * n₂).gcdA (V * n₁)) hΔ hU hV hs hn₁ ht
      (sharedCRTCanonicalInverse_relation Δ U V n₁ n₂ hcop)
  have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hp
  push_cast at hc
  have hu : IsUnit (((Δ * U * n₂ : ℕ) : ZMod (V * n₁))) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop
  simp only [Kloosterman.reciprocalPhase, ite_eq_left hu]
  rw [← zmod_bezoutA_inverse (Δ * U * n₂) (V * n₁) hcop, ← Int.cast_mul,
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (2 * (Real.pi : ℂ) * Complex.I * (h : ℂ)) * hc

end

end Erdos287.PairPrimeMoment
