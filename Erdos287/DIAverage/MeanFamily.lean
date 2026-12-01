import Erdos287.DIAverage.FamilyCauchy
import Erdos287.DIAverage.ClosedProductEnergy

/-! The averaged native band family with all actual product-level energies paid. -/

namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform DIBilinear
open SpectralProbe.ExchangeBudget

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def averagedFamilyBudget (U V Q D Y d F A B Cgeo : ℝ) : ℝ :=
  (averagedDIEnvelope Y d * averagedLevelGain (U * V) V Cgeo) *
    Real.sqrt (2 * D ^ 2 * U * (Real.exp 4300000 * F * (1 + Real.log (2 * (U * V))) ^ 2 * (U * V) * A)) *
    Real.sqrt ((Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * B)

theorem mixed_band_family_averaged_bound {U V P Q Cgeo D Y d : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hP : 1 ≤ P) (hQ : 0 < Q) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ))
    (w : ∀ q : dyadicPairWindow U V, CuspNormalizer.Data q.val.1 q.val.2)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : dyadicPairWindow U V → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (g : dyadicPairWindow U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnPlo : ∀ n ∈ I, P ≤ (n.natAbs : ℝ)) (hnPhi : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (same : Bool) (T : ℝ) (hT : 1 / 4 ≤ T)
    (hgapI : ∀ (N : ℕ+) (S : ℝ), 1 / 4 ≤ S → SingleExchange.RadialGap N.pos S I hn0)
    (hgapJ : ∀ q, SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q) T J hm0)
    {F : ℝ} (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) → ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖∑ q : dyadicPairWindow U V, ((D * Real.sqrt (q.val.1 : ℝ) : ℝ) : ℂ) *
      mixedBandPairing hU (zero_lt_one.trans_le hV) w I J a b hn0 hm0 g hY same T q‖ ≤
      averagedFamilyBudget U V Q D Y d F (coefficientMass I a)
        (∑ q : dyadicPairWindow U V, ∑ n ∈ J, ‖b q n‖ ^ 2) Cgeo := by
  have hV0 : 0 < V := zero_lt_one.trans_le hV
  have hp := mixed_band_family_cauchy hU hV0 (zero_lt_one.trans_le hP) hQ hD hd
    w I J a b hn0 hm0 g hY hg hscale hnPhi hmQ same T hT
    (fun q => hgapI (closedPairLevel q) T hT) hgapJ
  have hfirst : (∑ q : dyadicPairWindow U V,
      firstFamilyEnergy hU hV0 P ((U * V) ^ (31 / 16 : ℝ) / P) I a hn0 q) ≤
      Real.exp 4300000 * F * (1 + Real.log (2 * (U * V))) ^ 2 * (U * V) * coefficientMass I a := by
    simpa only [firstFamilyEnergy, closedPairLevel, PNat.mk_coe, coefficientMass] using
      closed_product_first_energy_bound hU.le hV hP hPL (1 / 4) le_rfl
        I a hn0 hnPlo hnPhi hgapI hF hdiv
  have hK : 0 ≤ averagedDIEnvelope Y d * averagedLevelGain (U * V) V Cgeo :=
    mul_nonneg (averagedDIEnvelope_nonneg hY hd) (averagedLevelGain_nonneg _ _ _)
  apply hp.trans
  unfold averagedFamilyBudget
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hfirst (by positivity))) hK) (Real.sqrt_nonneg _)

end
end Erdos287.DIAverage
