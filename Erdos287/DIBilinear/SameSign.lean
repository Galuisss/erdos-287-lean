import Erdos287.DIBilinear.SameSignTrace
import Erdos287.DIBilinear.FixedOpposite
import Erdos287.SpectralProbe.MixedHolomorphicMatrixBound

/-! The full native mixed same-sign geometry with its fixed-level two-column bound. -/

namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  BesselTransform HolomorphicPoincare DoubleHeight
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def sameSignDIBudget {Y : ℝ} (g : LogTest Y) : ℝ := 400 * derivativeBudget g + fixedDIBudget g

lemma sameSignDIBudget_nonneg {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) : 0 ≤ sameSignDIBudget g :=
  add_nonneg (mul_nonneg (by norm_num) (derivativeBudget_nonneg g)) (fixedDIBudget_nonneg g hY)

theorem mixedHolomorphicPairing_bound {u v : ℕ} [NeZero (u * v)] (w : CuspNormalizer.Data u v)
    (hu : 0 < u) {Y : ℝ} (g : LogTest Y) (I J : Finset ℕ) (a b : ℕ → ℂ)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (hmP : ∀ m ∈ I, (m : ℝ) ≤ 2 * P) (hnQ : ∀ n ∈ J, (n : ℝ) ≤ 2 * Q) :
    ‖mixedHolomorphicPairing w hu g I J a b‖ ≤ 400 * derivativeBudget g *
      Real.sqrt ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
      Real.sqrt ((1 + Q / (u * v : ℕ)) * ∑ n ∈ J, ‖b n‖ ^ 2) := by
  have he : mixedHolomorphicPairing w hu g I J a b =
      ∑ m ∈ I, ∑ n ∈ J, (star (a m) * b n) * mixedNeumannHolomorphicSpectrum w hu g n m := by
    unfold mixedHolomorphicPairing
    rw [Finset.sum_coe_sort I (fun m => ∑ n : J,
      (star (a m) * b n) * mixedNeumannHolomorphicSpectrum w hu g n m)]
    apply Finset.sum_congr rfl
    intro m hmI
    exact Finset.sum_coe_sort J (fun n => (star (a m) * b n) * mixedNeumannHolomorphicSpectrum w hu g n m)
  rw [he]
  exact mixedNeumannHolomorphicSpectrum_bilinear_bound w hu g I J a b hP hQ hm hn hmP hnQ

theorem sameSign_mixed_geometry_bound {u v : ℕ} [NeZero (u * v)] (w : CuspNormalizer.Data u v)
    (hu : 1 < u) (hv : 0 < v) (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    {P Q Y : ℝ} (hP : 0 < P) (hQ : 0 < Q) (g : LogTest Y) (hY : 1 ≤ Y)
    (hmP : ∀ m ∈ I, (m : ℝ) ≤ 2 * P) (hnQ : ∀ n ∈ J, (n : ℝ) ≤ 2 * Q)
    (hgapI : ∀ U : ℝ, SingleExchange.RadialGap (Nat.mul_pos (by omega : 0 < u) hv) U
      (natCarrier I) (natCarrier_nonzero I hm))
    (hgapJ : ∀ U : ℝ, SingleExchange.RadialGap (Nat.mul_pos (by omega : 0 < u) hv) U
      (natCarrier J) (natCarrier_nonzero J hn)) :
    ‖sameSignMixedGeometry (by omega : 0 < u) hv I J a b hm hn g (zero_lt_one.trans_le hY)‖ ≤
      sameSignDIBudget g * exceptionalLevelGain (u * v) P Q Y *
        Real.sqrt ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt ((1 + Q / (u * v : ℕ)) * ∑ n ∈ J, ‖b n‖ ^ 2) := by
  let hu0 : 0 < u := by omega
  let hN := Nat.mul_pos hu0 hv
  have ht := (native_sameSign_mixed_columns_trace w hu hv I J a b hm hn g hY hgapI hgapJ).norm
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hmaass := sameSign_mixed_band_bound w hu0 hv (j : ℝ) (by linarith)
    (natCarrier I) (natCarrier J) (natCoefficient a) (natCoefficient b) hP hQ g hY
    (natCarrier_nonzero I hm) (natCarrier_nonzero J hn) (natCarrier_length I hmP) (natCarrier_length J hnQ)
    (hgapI _) (hgapJ _)
  rw [← natBandColumn_eq hN _ I a hm, ← natBandColumn_eq hN _ J b hn,
    natCoefficient_energy I a, natCoefficient_energy J b] at hmaass
  have hholo := mixedHolomorphicPairing_bound w hu0 g I J a b hP hQ hm hn hmP hnQ
  have hG := one_le_exceptionalLevelGain (u * v) P Q Y
  have hD := derivativeBudget_nonneg g
  have hB := fixedDIBudget_nonneg g hY
  have hN0 : (0 : ℝ) < (u * v : ℕ) := by exact_mod_cast hN
  apply (norm_sub_le _ _).trans
  apply (add_le_add hholo hmaass).trans
  unfold sameSignDIBudget
  have hprod : 0 ≤ Real.sqrt ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
      Real.sqrt ((1 + Q / (u * v : ℕ)) * ∑ n ∈ J, ‖b n‖ ^ 2) := by positivity
  have hh := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 400) hD) hG) hprod
  nlinarith

end
end Erdos287.DIBilinear
