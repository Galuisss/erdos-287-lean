import Erdos287.DIBilinear.FullWeight

/-! The complete fixed-level DI pairing, including the original exceptional surface band. -/

namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

lemma one_le_exceptionalLevelGain (N : ℕ) (P Q Y : ℝ) :
    1 ≤ exceptionalLevelGain N P Q Y :=
  Real.one_le_rpow (le_max_left _ _) (by norm_num)

theorem full_spectral_bilinear_bound {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hY : 0 < Y)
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
      (C * exceptionalLevelGain N P Q Y * (Real.exp 301000 + 100000000)) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ n ∈ J, ‖b n‖ ^ 2) := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let s := fullRootWeight M N P
  let t := fullRootWeight M N Q
  let G := exceptionalLevelGain N P Q Y
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : ∀ᵐ r ∂scalarMeasure M hM y, r.val ∈ Icc SingleExchange.lowerExceptionalEdge U := by
    rw [hnu]
    exact SingleExchange.bandCoefficientVector_scalar_support hN U J b hm0 hgapJ
  have hpt : ∀ᵐ r ∂scalarMeasure M hM y, ‖f r‖ ≤ (C * G) * s r * t r := by
    filter_upwards [hmem] with r hr
    by_cases hregular : 1 / 4 ≤ r.val
    · have hs := fullRootWeight_regular M N P r hregular
      have ht := fullRootWeight_regular M N Q r hregular
      change ‖f r‖ ≤ (C * G) * fullRootWeight M N P r * fullRootWeight M N Q r
      rw [hs, ht, mul_assoc]
      rw [Real.mul_self_sqrt (decayingRegularSurfaceWeight_nonneg _)]
      exact (hreg r hregular).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hC (one_le_exceptionalLevelGain N P Q Y))
        (decayingRegularSurfaceWeight_nonneg _))
    · have hrE : r.val ∈ exceptionalSpectralBand := ⟨hr.1, (lt_of_not_ge hregular).le⟩
      have hpar := exceptionalSpectralBand_parameter hrE
      have hbal := exceptional_growth_balance hY
        (lt_of_lt_of_le zero_lt_one (le_max_left 1 ((N : ℝ) / P)))
        (lt_of_lt_of_le zero_lt_one (le_max_left 1 ((N : ℝ) / Q))) hpar.1 hpar.2
      have hgain := exceptional_level_gain_le (Y := Y) hN0 hP hQ (by norm_num : (0 : ℝ) ≤ 7 / 64)
      have hpowP := Real.rpow_nonneg (le_trans zero_le_one (le_max_left 1 ((N : ℝ) / P))) (Real.sqrt (1 / 4 - r.val))
      have hpowQ := Real.rpow_nonneg (le_trans zero_le_one (le_max_left 1 ((N : ℝ) / Q))) (Real.sqrt (1 / 4 - r.val))
      have hh := hbal.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgain hpowP) hpowQ)
      have hh' := (hexc r hrE).trans (mul_le_mul_of_nonneg_left hh hC)
      change ‖f r‖ ≤ (C * G) * fullRootWeight M N P r * fullRootWeight M N Q r
      rw [fullRootWeight_exceptional M N P r hrE.2, fullRootWeight_exceptional M N Q r hrE.2]
      convert hh' using 1 <;> dsimp only [G, exceptionalLevelGain, exceptionalRootWeight, ContinuousMap.coe_mk] <;> ring
  have hcs := complexContinuousCalculus_weighted_cauchy M hM f s t (fullRootWeight_pos M N P) x y hpt
  have ha : (∫ r, s r ^ 2 ∂scalarMeasure M hM x) ≤
      (Real.exp 301000 + 100000000) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
    change (∫ r, fullRootWeight (bandLaplacian hN U) N P r ^ 2
      ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) x) ≤ _
    rw [hmu]
    exact fullRootWeight_column_mass hN U hU I a hP hn0 hnP hgapI
  have hb : (∫ r, t r ^ 2 ∂scalarMeasure M hM y) ≤
      (Real.exp 301000 + 100000000) * (1 + Q / N) * ∑ n ∈ J, ‖b n‖ ^ 2 := by
    change (∫ r, fullRootWeight (bandLaplacian hN U) N Q r ^ 2
      ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) y) ≤ _
    rw [hnu]
    exact fullRootWeight_column_mass hN U hU J b hQ hm0 hmQ hgapJ
  have hp := mul_le_mul ha hb (integral_nonneg (fun r => sq_nonneg (t r))) (by positivity)
  apply hcs.trans
  convert mul_le_mul_of_nonneg_left hp (sq_nonneg (C * G)) using 1 <;> ring

end
end Erdos287.DIBilinear
