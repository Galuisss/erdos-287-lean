import Erdos287.RootDistributionReduction.TypeIISharedShort.SecondTail.RoundedScale
import Erdos287.RootDistributionReduction.TypeIISharedShort.SecondTail.LengthLower
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.JoinedSource

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MaassPoincare DIAverage DIMellin DIBilinear SpectralProbe
open scoped Classical

attribute [local irreducible] sieveDimension M26

theorem sharedShortDIPhysical_rounded_source_fixed_bound_M26 {N₀ U V D C Q Vshort b : ℝ}
    (hN₀ : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N₀)
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 1 ≤ D) (hC : 0 ≤ C) (hQ : 0 < Q)
    (hQL : Q ≤ U * V) (hshort : N₀ ^ (2 * sieveDelta) ≤ Vshort)
    (hb : 0 ≤ b) (hbN : b ≤ N₀ ^ DITail.omega) (d : ℕ) (hd : (d : ℝ) ≤ N₀ ^ DITail.omega)
    (hshortC : Vshort ≤ b * d * C) (j : ℕ)
    (hj : j ∈ range (secondHRoundIndex (DITail.height N₀ V C D) + 1))
    (hgap : ∀ (L : ℕ+) (s : ℝ) (I : Finset ℤ) (hI : ∀ m ∈ I, m ≠ 0), 1 / 4 ≤ s →
      SingleExchange.RadialGap L.pos s I hI)
    (negativeH negativeW : Bool) (Δ : ℕ) (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ)
    (N H : Finset ℕ) (J : ℕ → ℕ → ℕ) (β : ℕ → ℕ → ℕ → ℕ → ℂ)
    (τ z y : ℝ) (a : ℤ) (Js : Finset ℕ) (W : Finset ℤ) :
    let P := secondHWindowScale j
    let Y := V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q))
    ‖sharedShortJointSignedBlock D C P Q U V negativeH negativeW
      (sharedShortDIPhysicalB Δ A K Kt ℓ G N H J β τ z y a Js W)‖ ≤
      Real.exp 4200000 * blockCoefficient U V P Q Y D (naturalSourceGain 0 (2 * V * C / D) P)
        (columnEnergy Q (sharedShortDIPhysicalCoefficient (U := U) (V := V) Δ negativeW
          A K Kt ℓ G N H J β τ z y a Js W)) (fixedLevelGain U (C / (2 * Real.pi))) := by
  dsimp only
  have hClower := typeIIShared_second_C_lower_M26 hN₀ hshort hC hb hbN d hd hshortC
  have hC0 : 0 < C := (Real.rpow_pos_of_pos (pos_of_M26_quarter_le hN₀) _).trans_le hClower
  have hY := typeIIShared_second_rounded_physical_scale_M26 hN₀ hD hClower hV
    (zero_lt_one.trans hU) hQ hQL hj
  exact sharedShortDIPhysical_source_fixed_bound hU hV (zero_lt_one.trans_le hD) hC0
    (zero_lt_one.trans_le (secondHWindowScale_one_le j)) hQ hY rfl hgap
    negativeH negativeW Δ A K Kt ℓ G N H J β τ z y a Js W

end
end Erdos287.PairPrimeMoment
