import Erdos287.DIAverage.Subfamily.Cauchy
import Erdos287.DIAverage.MeanFamily

/-! The complete averaged mixed band estimate on an actual finite modulus subfamily. -/

namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform DIBilinear
open SpectralProbe.ExchangeBudget

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem mixed_band_subfamily_averaged_bound {U V P Q Cgeo D Y d : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hP : 1 ≤ P) (hQ : 0 < Q) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ)) (S : Finset (dyadicPairWindow U V))
    (w : ∀ p : S, CuspNormalizer.Data p.val.val.1 p.val.val.2)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : S → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (g : S → LogTest Y) (hY : 1 ≤ Y) (hg : ∀ p, derivativeBudget (g p) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnPlo : ∀ n ∈ I, P ≤ (n.natAbs : ℝ)) (hnPhi : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (same : Bool) (T : ℝ) (hT : 1 / 4 ≤ T)
    (hgapI : ∀ (N : ℕ+) (R : ℝ), 1 / 4 ≤ R → SingleExchange.RadialGap N.pos R I hn0)
    (hgapJ : ∀ p : S, SingleExchange.RadialGap
      (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) p.val) T J hm0)
    {F : ℝ} (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) → ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖∑ p : S, ((D * Real.sqrt (p.val.val.1 : ℝ) : ℝ) : ℂ) *
      subfamilyMixedBandPairing hU (zero_lt_one.trans_le hV) S w I J a b hn0 hm0 g hY same T p‖ ≤
      averagedFamilyBudget U V Q D Y d F (coefficientMass I a) (∑ p : S, ∑ n ∈ J, ‖b p n‖ ^ 2) Cgeo := by
  have hV0 := zero_lt_one.trans_le hV
  have hU0 := zero_lt_one.trans hU
  have hP0 := zero_lt_one.trans_le hP
  have hZ : 0 < (U * V) ^ (31 / 16 : ℝ) / P := div_pos (Real.rpow_pos_of_pos (mul_pos hU0 hV0) _) hP0
  have hp := mixed_band_subfamily_cauchy hU hV0 hP0 hQ hD hd S w I J a b hn0 hm0 g hY hg hscale
    hnPhi hmQ same T hT (fun p => hgapI (closedPairLevel p.val) T hT) hgapJ
  have hfirstAll : (∑ q : dyadicPairWindow U V,
      firstFamilyEnergy hU hV0 P ((U * V) ^ (31 / 16 : ℝ) / P) I a hn0 q) ≤
      Real.exp 4300000 * F * (1 + Real.log (2 * (U * V))) ^ 2 * (U * V) * coefficientMass I a := by
    simpa only [firstFamilyEnergy, closedPairLevel, PNat.mk_coe, coefficientMass] using
      closed_product_first_energy_bound hU.le hV hP hPL (1 / 4) le_rfl
        I a hn0 hnPlo hnPhi hgapI hF hdiv
  have hfirst : (∑ p : S,
      firstFamilyEnergy hU hV0 P ((U * V) ^ (31 / 16 : ℝ) / P) I a hn0 p.val) ≤
      Real.exp 4300000 * F * (1 + Real.log (2 * (U * V))) ^ 2 * (U * V) * coefficientMass I a := by
    apply (show (∑ p : S, firstFamilyEnergy hU hV0 P ((U * V) ^ (31 / 16 : ℝ) / P) I a hn0 p.val) ≤
      ∑ q : dyadicPairWindow U V, firstFamilyEnergy hU hV0 P ((U * V) ^ (31 / 16 : ℝ) / P) I a hn0 q from ?_).trans hfirstAll
    rw [Finset.sum_coe_sort S]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun q _ _ => firstFamilyEnergy_nonneg hU hV0 hP0.le hZ.le I a hn0 q)
  have hK : 0 ≤ averagedDIEnvelope Y d * averagedLevelGain (U * V) V Cgeo :=
    mul_nonneg (averagedDIEnvelope_nonneg hY hd) (averagedLevelGain_nonneg _ _ _)
  apply hp.trans
  unfold averagedFamilyBudget
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hfirst (by positivity))) hK) (Real.sqrt_nonneg _)

end
end Erdos287.DIAverage
