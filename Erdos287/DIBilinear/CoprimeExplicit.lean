import Erdos287.DIBilinear.CoprimeFixed
import Erdos287.DIBilinear.NativeNormalization
import Erdos287.DIAverage.SameSignGeometry.Support

/-! Uniform physical normalization of the two fixed-gain coprime DI blocks. -/

namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DoubleHeight
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

lemma fixed_explicit_envelope_bound {U V Y d : ℝ} (hU : 1 < U) (hV : 1 ≤ V)
    (hY : 1 ≤ Y) (hd : 0 ≤ d) :
    8 * sameSignDIEnvelope Y d ≤
      Real.exp 3100000 * (1 + Real.log (2 * Y)) * (1 + Real.log (2 * (U * V))) * d := by
  have hL : 1 ≤ U * V := by nlinarith [mul_nonneg (by linarith : 0 ≤ U - 1) (by linarith : 0 ≤ V - 1)]
  have hKL : 1 ≤ 1 + Real.log (2 * (U * V)) := by
    linarith [Real.log_nonneg (show 1 ≤ 2 * (U * V) by linarith)]
  have hKY : 0 ≤ 1 + Real.log (2 * Y) := by linarith [Real.log_nonneg (show 1 ≤ 2 * Y by linarith)]
  apply (eight_sameSignDIEnvelope_bound hY hd).trans
  have he : Real.exp 304000 ≤ Real.exp 3100000 := Real.exp_le_exp.mpr (by norm_num)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (he.trans (le_mul_of_one_le_right (Real.exp_pos _).le hKL)) hKY) hd
  convert hh using 1 <;> ring

def coprimeOppositeRawFixedGeometry {U V Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (I J : Finset ℤ) (a b : DIAverage.coprimeDyadicPairs U V → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : DIAverage.coprimeDyadicPairs U V → LogTest Y) (hY : 0 < Y)
    (q : DIAverage.coprimeDyadicPairs U V) : ℂ :=
  mixedOppositeRawGeometry (u := q.val.val.1) (v := q.val.val.2)
    (DIAverage.coprimePair_left_pos q) (DIAverage.coprimePair_right_pos q)
    I J (fun n => conj (a q n)) (b q) hm hn (g q) hY

theorem opposite_coprime_fixed_raw_bound {U V C D P Q Y d : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hd : 0 ≤ d) (hY : 1 ≤ Y)
    (I J : Finset ℤ) (a b : DIAverage.coprimeDyadicPairs U V → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : DIAverage.coprimeDyadicPairs U V → LogTest Y) (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = C * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (ha : ∀ q, (∑ n ∈ I, ‖a q n‖ ^ 2) ≤ 2 * P)
    (hgapI : ∀ (q : DIAverage.coprimeDyadicPairs U V) (R : ℝ), 1 / 4 ≤ R →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) R I
        (fun m hmI => ne_of_lt (hm m hmI)))
    (hgapJ : ∀ (q : DIAverage.coprimeDyadicPairs U V) (R : ℝ), 1 / 4 ≤ R →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) R J
        (fun n hnJ => ne_of_gt (hn n hnJ))) :
    ‖∑ q : DIAverage.coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      coprimeOppositeRawFixedGeometry hU (zero_lt_one.trans_le hV) I J a b hm hn g (zero_lt_one.trans_le hY) q‖ ≤
      Real.exp 3100000 * (1 + Real.log (2 * Y)) * (1 + Real.log (2 * (U * V))) * d * D * U *
        Real.sqrt (V * P) * Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
          Real.sqrt (∑ q : DIAverage.coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖ ^ 2) * fixedLevelGain U C := by
  let hV0 := zero_lt_one.trans_le hV
  let W := D * U * Real.sqrt (V * P) * Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
    Real.sqrt (∑ q : DIAverage.coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖ ^ 2)
  have hU0 : 0 < U := zero_lt_one.trans hU
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hG := fixedLevelGain_nonneg U C
  have hb := opposite_coprime_fixed_bound hU hV0 hD hP hQ hd hY I J
    (fun q n => conj (a q n)) b hm hn g hg hscale hnP hmQ
    (fun q => by simpa only [Complex.norm_conj] using ha q)
    (fun q => DIAverage.radialGap_all_bands_of_quarter _ I _ (hgapI q))
    (fun q => DIAverage.radialGap_all_bands_of_quarter _ J _ (hgapJ q))
  let Z : ℂ := ∑ q : DIAverage.coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
    subfamilyOppositeFixedGeometry hU hV0 (DIAverage.coprimeDyadicPairs U V) I J
      (fun q n => conj (a q n)) b hm hn g (zero_lt_one.trans_le hY) q
  have hraw : (∑ q : DIAverage.coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      coprimeOppositeRawFixedGeometry hU hV0 I J a b hm hn g (zero_lt_one.trans_le hY) q) =
      (Real.pi / 2 : ℝ) • Z := by
    unfold coprimeOppositeRawFixedGeometry Z subfamilyOppositeFixedGeometry
    simp_rw [mixedOppositeRawGeometry_eq]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    simp only [Complex.real_smul]
    ring
  have hz : ‖Z‖ ≤ 4 * fixedDIEnvelope Y d * W * fixedLevelGain U C := by
    convert hb using 1 <;> dsimp only [Z, W] <;> ring
  have hEnv : fixedDIEnvelope Y d ≤ sameSignDIEnvelope Y d := by
    unfold sameSignDIEnvelope
    linarith
  have hc := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hEnv (by norm_num : (0 : ℝ) ≤ 8)).trans
      (fixed_explicit_envelope_bound hU hV hY hd)) (mul_nonneg hW hG)
  calc
    _ = (Real.pi / 2) * ‖Z‖ := by rw [hraw, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    _ ≤ 2 * ‖Z‖ := mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four] : Real.pi / 2 ≤ 2) (norm_nonneg _)
    _ ≤ 8 * fixedDIEnvelope Y d * W * fixedLevelGain U C := by nlinarith
    _ ≤ _ := by convert hc using 1 <;> dsimp only [W] <;> ring

theorem sameSign_coprime_fixed_raw_bound {U V C D P Q Y d : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hd : 0 ≤ d) (hY : 1 ≤ Y)
    (I J : Finset ℕ) (a b : DIAverage.coprimeDyadicPairs U V → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : DIAverage.coprimeDyadicPairs U V → LogTest Y) (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = C * V * Real.sqrt U / Real.sqrt (P * Q))
    (hmP : ∀ m ∈ I, (m : ℝ) ≤ 2 * P) (hnQ : ∀ n ∈ J, (n : ℝ) ≤ 2 * Q)
    (ha : ∀ q, (∑ n ∈ I, ‖a q n‖ ^ 2) ≤ 2 * P)
    (hgapI : ∀ (q : DIAverage.coprimeDyadicPairs U V) (R : ℝ), 1 / 4 ≤ R →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) R
        (natCarrier I) (natCarrier_nonzero I hm))
    (hgapJ : ∀ (q : DIAverage.coprimeDyadicPairs U V) (R : ℝ), 1 / 4 ≤ R →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) R
        (natCarrier J) (natCarrier_nonzero J hn)) :
    ‖∑ q : DIAverage.coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      subfamilySameSignFixedGeometry hU (zero_lt_one.trans_le hV) (DIAverage.coprimeDyadicPairs U V) I J
        (fun q n => conj (a q n)) b hm hn g (zero_lt_one.trans_le hY) q‖ ≤
      Real.exp 3100000 * (1 + Real.log (2 * Y)) * (1 + Real.log (2 * (U * V))) * d * D * U *
        Real.sqrt (V * P) * Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
          Real.sqrt (∑ q : DIAverage.coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖ ^ 2) * fixedLevelGain U C := by
  let hV0 := zero_lt_one.trans_le hV
  let W := D * U * Real.sqrt (V * P) * Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
    Real.sqrt (∑ q : DIAverage.coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖ ^ 2)
  have hU0 : 0 < U := zero_lt_one.trans hU
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hG := fixedLevelGain_nonneg U C
  have hb := sameSign_coprime_fixed_bound hU hV0 hD hP hQ hd hY I J
    (fun q n => conj (a q n)) b hm hn g hg hscale hmP hnQ
    (fun q => by simpa only [Complex.norm_conj] using ha q)
    (fun q => DIAverage.radialGap_all_bands_of_quarter _ _ _ (hgapI q))
    (fun q => DIAverage.radialGap_all_bands_of_quarter _ _ _ (hgapJ q))
  have hEnv : 4 * sameSignDIEnvelope Y d ≤
      Real.exp 3100000 * (1 + Real.log (2 * Y)) * (1 + Real.log (2 * (U * V))) * d :=
    (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 8) (sameSignDIEnvelope_nonneg hY hd)).trans
      (fixed_explicit_envelope_bound hU hV hY hd)
  apply hb.trans
  have hc := mul_le_mul_of_nonneg_right hEnv (mul_nonneg hW hG)
  convert hc using 1 <;> dsimp only [W] <;> ring

end
end Erdos287.DIBilinear
