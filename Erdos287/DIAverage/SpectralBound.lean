import Erdos287.DIAverage.ColumnWeight
import Erdos287.DIBilinear.FullBandBound

/-! Allocation of the full native DI pairing to one averaged and one fixed spectral column. -/

namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe DIBilinear
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem averaged_spectral_bilinear_bound {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hY : 0 < Y)
    {L V Cgeo : ℝ} (hL : 0 < L) (hlevel : L ≤ (N : ℝ))
    (hscale : Y ^ 2 * P * Q = Cgeo ^ 2 * V * L)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (hgapI : SingleExchange.RadialGap hN U I hn0) (hgapJ : SingleExchange.RadialGap hN U J hm0)
    (x y : Lp ℂ 2 (quotientArea N))
    (hmu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) x =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0))
    (hnu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) y =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U J b hm0))
    (f : C(spectrum ℝ (bandLaplacian hN U), ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hreg : ∀ r : spectrum ℝ (bandLaplacian hN U), 1 / 4 ≤ r.val →
      ‖f r‖ ≤ C * decayingRegularSurfaceWeight r.val)
    (hexc : ∀ r : spectrum ℝ (bandLaplacian hN U), r.val ∈ exceptionalSpectralBand →
      ‖f r‖ ≤ C * Y ^ (2 * Real.sqrt (1 / 4 - r.val))) :
    ‖inner ℂ x (complexContinuousCalculus (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) f y)‖ ^ 2 ≤
      (C * averagedLevelGain L V Cgeo) ^ 2 *
        (Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 +
          exceptionalSurfaceMass hN U (L ^ (31 / 16 : ℝ) / P) I (fun n => conj (a n)) hn0) *
        ((Real.exp 301000 + 100000000) * (1 + Q / N) * ∑ n ∈ J, ‖b n‖ ^ 2) := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let Z := L ^ (31 / 16 : ℝ) / P
  have hZ : 0 < Z := div_pos (Real.rpow_pos_of_pos hL _) hP
  let s := growthRootWeight M Z hZ
  let t := fullRootWeight M N Q
  let G := averagedLevelGain L V Cgeo
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : ∀ᵐ r ∂scalarMeasure M hM y, r.val ∈ Icc SingleExchange.lowerExceptionalEdge U := by
    rw [hnu]
    exact SingleExchange.bandCoefficientVector_scalar_support hN U J b hm0 hgapJ
  have hpt : ∀ᵐ r ∂scalarMeasure M hM y, ‖f r‖ ≤ (C * G) * s r * t r := by
    filter_upwards [hmem] with r hr
    by_cases hregular : 1 / 4 ≤ r.val
    · have hs : growthRootWeight M Z hZ r = Real.sqrt (decayingRegularSurfaceWeight r.val) := by
        change Z ^ Real.sqrt (1 / 4 - r.val) * Real.sqrt (decayingRegularSurfaceWeight r.val) = _
        rw [Real.sqrt_eq_zero_of_nonpos (by linarith), Real.rpow_zero, one_mul]
      have ht := fullRootWeight_regular M N Q r hregular
      change ‖f r‖ ≤ (C * G) * growthRootWeight M Z hZ r * fullRootWeight M N Q r
      rw [hs, ht, mul_assoc]
      rw [Real.mul_self_sqrt (decayingRegularSurfaceWeight_nonneg _)]
      exact (hreg r hregular).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hC (show 1 ≤ G from le_max_left _ _))
        (decayingRegularSurfaceWeight_nonneg _))
    · have hrE : r.val ∈ exceptionalSpectralBand := ⟨hr.1, (lt_of_not_ge hregular).le⟩
      have hpar := exceptionalSpectralBand_parameter hrE
      have hh := (hexc r hrE).trans (mul_le_mul_of_nonneg_left
        (averaged_exceptional_growth_balance hL hP hQ hY hlevel hpar.1 hpar.2 hscale) hC)
      have hs : growthRootWeight M Z hZ r = Z ^ Real.sqrt (1 / 4 - r.val) := by
        have hd : decayingRegularSurfaceWeight r.val = 1 := by
          simp only [decayingRegularSurfaceWeight, regularSurfaceWeight,
            Real.sqrt_eq_zero_of_nonpos (show r.val - 1 / 4 ≤ 0 by linarith [hrE.2]),
            mul_zero, Real.cosh_zero, one_div_one, add_zero, one_pow, div_one]
        change Z ^ Real.sqrt (1 / 4 - r.val) * Real.sqrt (decayingRegularSurfaceWeight r.val) = _
        rw [hd, Real.sqrt_one, mul_one]
      change ‖f r‖ ≤ (C * G) * growthRootWeight M Z hZ r * fullRootWeight M N Q r
      rw [hs, fullRootWeight_exceptional M N Q r hrE.2]
      convert hh using 1 <;> dsimp only [G, Z, exceptionalRootWeight, ContinuousMap.coe_mk] <;> ring
  have hcs := complexContinuousCalculus_weighted_cauchy M hM f s t (growthRootWeight_pos M Z hZ) x y hpt
  have ha : (∫ r, s r ^ 2 ∂scalarMeasure M hM x) ≤
      Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 +
        exceptionalSurfaceMass hN U Z I (fun n => conj (a n)) hn0 := by
    change (∫ r, growthRootWeight (bandLaplacian hN U) Z hZ r ^ 2
      ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) x) ≤ _
    rw [hmu]
    exact growthRootWeight_column_mass hN U hU Z hZ I a hP hn0 hnP hgapI
  have hb : (∫ r, t r ^ 2 ∂scalarMeasure M hM y) ≤
      (Real.exp 301000 + 100000000) * (1 + Q / N) * ∑ n ∈ J, ‖b n‖ ^ 2 := by
    change (∫ r, fullRootWeight (bandLaplacian hN U) N Q r ^ 2
      ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) y) ≤ _
    rw [hnu]
    exact fullRootWeight_column_mass hN U hU J b hQ hm0 hmQ hgapJ
  have hmass : 0 ≤ Real.exp 301000 * (1 + P / N) * (∑ n ∈ I, ‖a n‖ ^ 2) +
      exceptionalSurfaceMass hN U Z I (fun n => conj (a n)) hn0 :=
    add_nonneg (by positivity) (exceptionalSurfaceMass_nonneg hN U hZ.le I _ hn0)
  have hp := mul_le_mul ha hb (integral_nonneg (fun r => sq_nonneg (t r))) hmass
  apply hcs.trans
  convert mul_le_mul_of_nonneg_left hp (sq_nonneg (C * G)) using 1 <;> ring

end
end Erdos287.DIAverage
