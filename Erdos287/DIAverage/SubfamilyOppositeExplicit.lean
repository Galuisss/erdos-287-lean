import Erdos287.DIAverage.SubfamilyOpposite
import Erdos287.DIAverage.Constants
import Erdos287.DIBilinear.NativeNormalization

/-! The complete physical opposite-sign averaged DI bound with explicit constants. -/

namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DoubleHeight
open SpectralProbe.ExchangeBudget
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def subfamilyOppositeRawGeometry {U V Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (S : Finset (dyadicPairWindow U V))
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : S → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : S → LogTest Y) (hY : 0 < Y) (q : S) : ℂ :=
  mixedOppositeRawGeometry (u := q.val.val.1) (v := q.val.val.2)
    (by have hh := dyadicPairWindow_left_gt_one hU hV.le q.val; omega)
    (dyadicPairWindow_right_pos (zero_lt_one.trans hU).le hV q.val)
    I J (fun n => conj (a n)) (b q) hm hn (g q) hY

theorem opposite_subfamily_averaged_raw_bound {U V P Q Cgeo D Y d : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hP : 1 ≤ P) (hQ : 0 < Q) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ))
    (S : Finset (dyadicPairWindow U V))
    (w : ∀ q : S, CuspNormalizer.Data q.val.val.1 q.val.val.2)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : S → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : S → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnPlo : ∀ n ∈ I, P ≤ (n.natAbs : ℝ)) (hnPhi : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q) (ha : coefficientMass I a ≤ 2 * P)
    (hgapI : ∀ (N : ℕ+) (S : ℝ), 1 / 4 ≤ S → SingleExchange.RadialGap N.pos S I
      (fun m hmI => ne_of_lt (hm m hmI)))
    (hgapJ : ∀ (q : S) (R : ℝ), 1 / 4 ≤ R →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) R J
        (fun n hnJ => ne_of_gt (hn n hnJ)))
    {F : ℝ} (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) → ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖∑ q : S, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      subfamilyOppositeRawGeometry hU (zero_lt_one.trans_le hV) S I J a b hm hn g
        (zero_lt_one.trans_le hY) q‖ ≤
      Real.exp 3100000 * (1 + Real.log (2 * Y)) * (1 + Real.log (2 * (U * V))) * d * D * U *
        Real.sqrt (V * P) * Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
          Real.sqrt (∑ q : S, ∑ n ∈ J, ‖b q n‖ ^ 2) *
            Real.sqrt F * averagedLevelGain (U * V) V Cgeo := by
  let hV0 := zero_lt_one.trans_le hV
  let nativeSum : ℂ := ∑ q : S, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
    subfamilyOppositeGeometry hU hV0 S I J a b hm hn g
      (zero_lt_one.trans_le hY) q
  have hraw : (∑ q : S, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      subfamilyOppositeRawGeometry hU hV0 S I J a b hm hn g (zero_lt_one.trans_le hY) q) =
      (Real.pi / 2 : ℝ) • nativeSum := by
    unfold subfamilyOppositeRawGeometry nativeSum subfamilyOppositeGeometry
    simp_rw [mixedOppositeRawGeometry_eq]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    simp only [Complex.real_smul]
    ring
  have hb := opposite_subfamily_averaged_bound hU hV hP hQ hD hd hPL S w I J a b hm hn g hY hg hscale
    hnPlo hnPhi hmQ hgapI hgapJ hF hdiv
  change ‖nativeSum‖ ≤ _ at hb
  have hB : 0 ≤ ∑ q : S, ∑ n ∈ J, ‖b q n‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hc := averagedScalarBudget_with_holomorphic_bound hU hV (rfl : U * V = U * V) hP hQ hY hD hd hF
    (coefficientMass_nonneg I a) ha hB (show 1 ≤ averagedLevelGain (U * V) V Cgeo from le_max_left _ _)
  calc
    _ = (Real.pi / 2) * ‖nativeSum‖ := by
      rw [hraw, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    _ ≤ 2 * ‖nativeSum‖ := mul_le_mul_of_nonneg_right
      (by linarith [Real.pi_lt_four] : Real.pi / 2 ≤ 2) (norm_nonneg _)
    _ ≤ 2 * averagedFamilyBudget U V Q D Y d F (coefficientMass I a)
        (∑ q : S, ∑ n ∈ J, ‖b q n‖ ^ 2) Cgeo :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ ≤ _ := by
      apply (le_add_of_nonneg_right (show 0 ≤ 1600 * d * D * U * Real.sqrt (V * P) *
        Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
          Real.sqrt (∑ q : S, ∑ n ∈ J, ‖b q n‖ ^ 2) by positivity)).trans
      exact hc

end
end Erdos287.DIAverage
