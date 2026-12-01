import Erdos287.DIAverage.SpectralBound
import Erdos287.DIAverage.ProductColumnMass
import Erdos287.DIBilinear.SameSignBand

/-! The genuine mixed same-sign band pairing with the averaged first column. -/

namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform DIBilinear
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem sameSign_mixed_averaged_band_bound {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (T : ℝ) (hT : 1 / 4 ≤ T)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y L V Cgeo : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hL : 0 < L) (hlevel : L ≤ (u * v : ℕ))
    (hscale : Y ^ 2 * P * Q = Cgeo ^ 2 * V * L) (g : LogTest Y) (hY : 1 ≤ Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (hgapI : SingleExchange.RadialGap (Nat.mul_pos hu hv) T I hn0)
    (hgapJ : SingleExchange.RadialGap (Nat.mul_pos hu hv) T J hm0) :
    ‖inner ℂ (CuspTransport.unitary w hu
        (bandCoefficientVector (Nat.mul_pos hu hv) T I (fun n => conj (a n)) hn0))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) T)
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
        (completeSameSignProfile (Nat.mul_pos hu hv) T g hY)
        (bandCoefficientVector (Nat.mul_pos hu hv) T J b hm0))‖ ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * averagedLevelGain L V Cgeo) *
        Real.sqrt (Real.exp 301000 * (1 + P / (u * v : ℕ)) * (∑ n ∈ I, ‖a n‖ ^ 2) +
          exceptionalSurfaceMass (Nat.mul_pos hu hv) T (L ^ (31 / 16 : ℝ) / P) I a hn0) *
        Real.sqrt ((Real.exp 301000 + 100000000) * (1 + Q / (u * v : ℕ)) * ∑ n ∈ J, ‖b n‖ ^ 2) := by
  let hN := Nat.mul_pos hu hv
  have hh := averaged_spectral_bilinear_bound hN T hT I J (fun n => conj (a n)) b hP hQ
    (zero_lt_one.trans_le hY) hL hlevel hscale hn0 hm0 hnP hmQ hgapI hgapJ
    (CuspTransport.unitary w hu (bandCoefficientVector hN T I (fun n => conj (a n)) hn0))
    (bandCoefficientVector hN T J b hm0)
    (band_scalarMeasure_unitary w hu hv T (bandLaplacian_isSelfAdjoint hN T) _
      (bandCoefficientVector_projection hN T I (fun n => conj (a n)) hn0)) rfl
    (completeSameSignProfile hN T g hY)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (diRegularBudget_nonneg g hY))
    (fun r hr => by
      rw [completeSameSignProfile_regular hN T g hY r hr]
      exact (sameSignRegularProfile_upper hN T g hY r).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (diRegularBudget_nonneg g hY)
          (by norm_num : (1 : ℝ) ≤ 2)) (decayingRegularSurfaceWeight_nonneg _)))
    (fun r hr => by
      rw [completeSameSignProfile_exceptional hN T g hY r hr.2]
      exact sameSignExceptionalProfile_upper hN T g hY r hr)
  simp only [Complex.norm_conj, Complex.conj_conj] at hh
  have hN0 : (0 : ℝ) < u * v := by exact_mod_cast hN
  have hZ : 0 < L ^ (31 / 16 : ℝ) / P := div_pos (Real.rpow_pos_of_pos hL _) hP
  apply norm_le_sqrt_product
    (mul_nonneg (mul_nonneg (by norm_num) (diRegularBudget_nonneg g hY))
      (averagedLevelGain_nonneg _ _ _))
    (add_nonneg (by positivity) (exceptionalSurfaceMass_nonneg hN T hZ.le I a hn0)) (by positivity)
  exact hh

end
end Erdos287.DIAverage
