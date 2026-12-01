import Erdos287.DIAverage.SameSignGeometry.Trace

/-! The complete actual mixed same-sign averaged DI geometry on a finite modulus subfamily. -/

namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform DIBilinear
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem sameSign_subfamily_averaged_bound {U V P Q Cgeo D Y d : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hP : 1 ≤ P) (hQ : 0 < Q) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ)) (S : Finset (dyadicPairWindow U V))
    (w : ∀ p : S, CuspNormalizer.Data p.val.val.1 p.val.val.2)
    (I J : Finset ℕ) (a : ℕ → ℂ) (b : S → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : S → LogTest Y) (hY : 1 ≤ Y) (hg : ∀ p, derivativeBudget (g p) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hmPlo : ∀ m ∈ I, P ≤ (m : ℝ)) (hmPhi : ∀ m ∈ I, (m : ℝ) ≤ 2 * P)
    (hnQ : ∀ n ∈ J, (n : ℝ) ≤ 2 * Q) (hA : (∑ n ∈ I, ‖a n‖ ^ 2) ≤ 2 * P)
    (hgapI : ∀ (N : ℕ+) (T : ℝ), 1 / 4 ≤ T →
      SingleExchange.RadialGap N.pos T (natCarrier I) (natCarrier_nonzero I hm))
    (hgapJ : ∀ (p : S) (T : ℝ), 1 / 4 ≤ T → SingleExchange.RadialGap
      (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) p.val) T (natCarrier J) (natCarrier_nonzero J hn))
    {F : ℝ} (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) → ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖sameSignSubfamilyGeometry hU (zero_lt_one.trans_le hV) S D I J a b hm hn g (zero_lt_one.trans_le hY)‖ ≤
      Real.exp 3100000 * (1 + Real.log (2 * Y)) * (1 + Real.log (2 * (U * V))) * d * D * U *
        Real.sqrt (V * P) * Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
          Real.sqrt (∑ p : S, ∑ n ∈ J, ‖b p n‖ ^ 2) * Real.sqrt F * averagedLevelGain (U * V) V Cgeo := by
  have hV0 := zero_lt_one.trans_le hV
  have hU0 := zero_lt_one.trans hU
  have hP0 := zero_lt_one.trans_le hP
  have hG : 1 ≤ averagedLevelGain (U * V) V Cgeo := le_max_left _ _
  have hAn : 0 ≤ ∑ n ∈ I, ‖a n‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hBn : 0 ≤ ∑ p : S, ∑ n ∈ J, ‖b p n‖ ^ 2 := Finset.sum_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  let Budget := averagedScalarBudget U (U * V) Q Y D d F (∑ n ∈ I, ‖a n‖ ^ 2)
    (∑ p : S, ∑ n ∈ J, ‖b p n‖ ^ 2) (averagedLevelGain (U * V) V Cgeo)
  let Holo := 1600 * d * D * U * Real.sqrt (V * P) *
    Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
      Real.sqrt (∑ p : S, ∑ n ∈ J, ‖b p n‖ ^ 2)
  have hHolo : ‖sameSignHolomorphicFamily hU hV0 S w D I J a b g‖ ≤ Holo :=
    sameSignHolomorphicFamily_bound hU hV0 hP0 hQ hD hd S w I J a b hm hn g hg hmPhi hnQ hA
  have ht := (native_sameSign_subfamily_trace hU hV0 S w I J a b hm hn g hY hgapI hgapJ (D := D)).norm
  have hgeo : ‖sameSignSubfamilyGeometry hU hV0 S D I J a b hm hn g (zero_lt_one.trans_le hY)‖ ≤ Holo + Budget := by
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
    have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hT : (1 / 4 : ℝ) ≤ j := by linarith
    have hMaass := sameSignSubfamilyMaassFamily_bound hU hV hP hQ hD hd hPL S w I J a b hm hn g hY hg
      hscale hmPlo hmPhi hnQ (j : ℝ) hT hgapI (fun p => hgapJ p (j : ℝ) hT) hF hdiv
    exact (norm_sub_le _ _).trans (add_le_add hHolo hMaass)
  have hBudget : 0 ≤ Budget := by
    have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    dsimp only [Budget, averagedScalarBudget]
    positivity
  have hc := averagedScalarBudget_with_holomorphic_bound hU hV (rfl : U * V = U * V) hP hQ hY hD hd hF
    hAn hA hBn hG
  apply hgeo.trans
  apply (show Holo + Budget ≤ 2 * Budget + Holo by linarith).trans
  exact hc

end
end Erdos287.DIAverage
