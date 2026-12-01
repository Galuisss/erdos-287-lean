import Erdos287.DIBilinear.FullBandBound
import Erdos287.DoubleHeight.MixedBilinearTrace

/-! The native mixed opposite-sign geometric bound at a fixed level. -/

namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform DoubleHeight
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def fixedDIBudget {Y : ℝ} (g : LogTest Y) : ℝ :=
  2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) *
    (Real.exp 301000 + 100000000)

lemma fixedDIBudget_nonneg {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) : 0 ≤ fixedDIBudget g := by
  unfold fixedDIBudget
  exact mul_nonneg (mul_nonneg (by norm_num) (diRegularBudget_nonneg g hY)) (by positivity)

lemma norm_le_sqrt_product {z : ℂ} {K A B : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ‖z‖ ^ 2 ≤ K ^ 2 * A * B) : ‖z‖ ≤ K * Real.sqrt A * Real.sqrt B := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  convert h using 1
  rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]

theorem opposite_mixed_band_bound {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)
    (U : ℝ) (hU : 1 / 4 ≤ U) (I J : Finset ℤ) (a b : ℤ → ℂ)
    {P Q Y : ℝ} (hP : 0 < P) (hQ : 0 < Q) (g : LogTest Y) (hY : 1 ≤ Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (hgapI : SingleExchange.RadialGap (Nat.mul_pos hu hv) U I hn0)
    (hgapJ : SingleExchange.RadialGap (Nat.mul_pos hu hv) U J hm0) :
    ‖inner ℂ (CuspTransport.unitary w hu (bandCoefficientVector (Nat.mul_pos hu hv) U I a hn0))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) U)
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
        (oppositeRegularProfile (Nat.mul_pos hu hv) U g)
        (bandCoefficientVector (Nat.mul_pos hu hv) U J b hm0))‖ ≤
      fixedDIBudget g * exceptionalLevelGain (u * v) P Q Y *
        Real.sqrt ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt ((1 + Q / (u * v : ℕ)) * ∑ n ∈ J, ‖b n‖ ^ 2) := by
  let hN := Nat.mul_pos hu hv
  have hh := full_spectral_bilinear_bound hN U hU I J a b hP hQ (zero_lt_one.trans_le hY)
    hn0 hm0 hnP hmQ hgapI hgapJ
    (CuspTransport.unitary w hu (bandCoefficientVector hN U I a hn0))
    (bandCoefficientVector hN U J b hm0)
    (band_scalarMeasure_unitary w hu hv U (bandLaplacian_isSelfAdjoint hN U) _
      (bandCoefficientVector_projection hN U I a hn0)) rfl
    (oppositeRegularProfile hN U g) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (diRegularBudget_nonneg g hY))
    (fun r hr => (oppositeRegularProfile_upper hN U g hY r hr).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (diRegularBudget_nonneg g hY) (by norm_num : (1 : ℝ) ≤ 2))
        (decayingRegularSurfaceWeight_nonneg _)))
    (oppositeRegularProfile_exceptional_upper hN U g hY)
  have hN0 : (0 : ℝ) < u * v := by exact_mod_cast hN
  apply norm_le_sqrt_product
    (mul_nonneg (fixedDIBudget_nonneg g hY) (exceptionalLevelGain_nonneg _ _ _ _)) (by positivity) (by positivity)
  convert hh using 1
  unfold fixedDIBudget
  ring

theorem opposite_mixed_geometry_bound {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    {P Q Y : ℝ} (hP : 0 < P) (hQ : 0 < Q) (g : LogTest Y) (hY : 1 ≤ Y)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (hgapI : ∀ U : ℝ, SingleExchange.RadialGap (Nat.mul_pos (by omega : 0 < u) hv) U I
      (fun m hmI => ne_of_lt (hm m hmI)))
    (hgapJ : ∀ U : ℝ, SingleExchange.RadialGap (Nat.mul_pos (by omega : 0 < u) hv) U J
      (fun n hnJ => ne_of_gt (hn n hnJ))) :
    ‖mixedOppositeBilinearGeometry (by omega : 0 < u) hv I J a b hm hn g
      (zero_lt_one.trans_le hY)‖ ≤
      fixedDIBudget g * exceptionalLevelGain (u * v) P Q Y *
        Real.sqrt ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt ((1 + Q / (u * v : ℕ)) * ∑ n ∈ J, ‖b n‖ ^ 2) := by
  have ht := (native_opposite_mixed_bilinear_trace w hu hv I J a b hm hn g
    (zero_lt_one.trans_le hY)).norm
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  exact opposite_mixed_band_bound w (by omega) hv (j : ℝ) (by linarith) I J a b hP hQ g hY
    (fun m hmI => ne_of_lt (hm m hmI)) (fun n hnJ => ne_of_gt (hn n hnJ)) hnP hmQ (hgapI _) (hgapJ _)

end
end Erdos287.DIBilinear
