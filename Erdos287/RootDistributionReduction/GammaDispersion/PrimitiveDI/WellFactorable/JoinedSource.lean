import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.JoinedCoefficient
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Fixed

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MaassPoincare DIAverage DIMellin DIBilinear SpectralProbe
open scoped Classical

def sharedShortDIPhysicalB (Δ : ℕ) (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ) (N H : Finset ℕ)
    (J : ℕ → ℕ → ℕ) (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ z y : ℝ) (a : ℤ)
    (Js : Finset ℕ) (W : Finset ℤ) (u v : ℕ) (w : ℤ) : ℂ :=
  if Δ ∣ u ∧ (v, u / Δ, w) ∈ A ×ˢ (Js ×ˢ W) then
    sharedShortDIJoinedColumn A K Kt ℓ G N H J β τ z y a v (u / Δ) w else 0

theorem sharedShortDIPhysicalCoefficient_eq_joint {U V : ℝ} (Δ : ℕ) (negativeW : Bool)
    (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ) (N H : Finset ℕ) (J : ℕ → ℕ → ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ z y : ℝ) (a : ℤ) (Js : Finset ℕ) (W : Finset ℤ) :
    sharedShortDIPhysicalCoefficient (U := U) (V := V) Δ negativeW A K Kt ℓ G N H J β τ z y a Js W =
      sharedShortJointSignedCoefficient negativeW (sharedShortDIPhysicalB Δ A K Kt ℓ G N H J β τ z y a Js W) := rfl

theorem sharedShortDIPhysical_signed_dictionary {U V : ℝ} (D C P Q : ℝ)
    (negativeH negativeW : Bool) (Δ : ℕ) (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ)
    (N H : Finset ℕ) (J : ℕ → ℕ → ℕ) (β : ℕ → ℕ → ℕ → ℕ → ℂ)
    (τ z y : ℝ) (a : ℤ) (Js : Finset ℕ) (W : Finset ℤ) :
    sharedShortJointSignedBlock D C P Q U V negativeH negativeW
      (sharedShortDIPhysicalB Δ A K Kt ℓ G N H J β τ z y a Js W) =
      typeISecondCFullSwitch D C P Q negativeH (Bool.xor negativeH negativeW)
        (sharedShortDIPhysicalCoefficient (U := U) (V := V) Δ negativeW A K Kt ℓ G N H J β τ z y a Js W) :=
  sharedShort_joint_signed_dictionary D C P Q negativeH negativeW _

theorem sharedShortDIPhysical_source_fixed_bound {U V D C P Q Y : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (hgap : ∀ (L : ℕ+) (s : ℝ) (I : Finset ℤ) (hI : ∀ m ∈ I, m ≠ 0), 1 / 4 ≤ s →
      SingleExchange.RadialGap L.pos s I hI)
    (negativeH negativeW : Bool) (Δ : ℕ) (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ)
    (N H : Finset ℕ) (J : ℕ → ℕ → ℕ) (β : ℕ → ℕ → ℕ → ℕ → ℂ)
    (τ z y : ℝ) (a : ℤ) (Js : Finset ℕ) (W : Finset ℤ) :
    ‖sharedShortJointSignedBlock D C P Q U V negativeH negativeW
      (sharedShortDIPhysicalB Δ A K Kt ℓ G N H J β τ z y a Js W)‖ ≤
      Real.exp 4200000 * blockCoefficient U V P Q Y D (naturalSourceGain 0 (2 * V * C / D) P)
        (columnEnergy Q (sharedShortDIPhysicalCoefficient (U := U) (V := V) Δ negativeW
          A K Kt ℓ G N H J β τ z y a Js W)) (fixedLevelGain U (C / (2 * Real.pi))) := by
  rw [sharedShortDIPhysical_signed_dictionary]
  unfold typeISecondCFullSwitch
  split_ifs
  · exact typeISecondCOppositeFullSource_fixed_bound hU hV hD hC hP hQ hY hscale negativeH _
      (fun q s hs ↦ hgap ⟨_, dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val⟩ s _ _ hs)
      (fun q s hs ↦ hgap ⟨_, dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val⟩ s _ _ hs)
  · exact typeISecondCSameSignFullSource_fixed_bound hU hV hD hC hP hQ hY hscale negativeH _
      (fun q s hs ↦ hgap ⟨_, dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val⟩ s _ _ hs)
      (fun q s hs ↦ hgap ⟨_, dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val⟩ s _ _ hs)

end

end Erdos287.PairPrimeMoment
