import Erdos287.DIBilinear.CompleteProfile
import Erdos287.DIBilinear.Opposite

/-! Full positive same-sign Maass pairings at the normalized cusp pair. -/

namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem sameSign_mixed_band_bound {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)
    (U : ℝ) (hU : 1 / 4 ≤ U) (I J : Finset ℤ) (a b : ℤ → ℂ)
    {P Q Y : ℝ} (hP : 0 < P) (hQ : 0 < Q) (g : LogTest Y) (hY : 1 ≤ Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (hgapI : SingleExchange.RadialGap (Nat.mul_pos hu hv) U I hn0)
    (hgapJ : SingleExchange.RadialGap (Nat.mul_pos hu hv) U J hm0) :
    ‖inner ℂ (CuspTransport.unitary w hu (bandCoefficientVector (Nat.mul_pos hu hv) U I a hn0))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) U)
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
        (completeSameSignProfile (Nat.mul_pos hu hv) U g hY)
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
    (completeSameSignProfile hN U g hY) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (diRegularBudget_nonneg g hY))
    (fun r hr => by
      rw [completeSameSignProfile_regular hN U g hY r hr]
      exact (sameSignRegularProfile_upper hN U g hY r).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (diRegularBudget_nonneg g hY) (by norm_num : (1 : ℝ) ≤ 2))
          (decayingRegularSurfaceWeight_nonneg _)))
    (fun r hr => by
      rw [completeSameSignProfile_exceptional hN U g hY r hr.2]
      exact sameSignExceptionalProfile_upper hN U g hY r hr)
  have hN0 : (0 : ℝ) < u * v := by exact_mod_cast hN
  apply norm_le_sqrt_product
    (mul_nonneg (fixedDIBudget_nonneg g hY) (exceptionalLevelGain_nonneg _ _ _ _)) (by positivity) (by positivity)
  convert hh using 1
  unfold fixedDIBudget
  ring

end
end Erdos287.DIBilinear
