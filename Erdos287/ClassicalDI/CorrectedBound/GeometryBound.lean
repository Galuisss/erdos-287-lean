import Erdos287.ClassicalDI.CorrectedBound.GeometryTrace
import Erdos287.DIAverage.SubfamilyOppositeExplicit

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralProbe BesselTransform
  DIBilinear DIAverage
open scoped ComplexConjugate Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def spectralFamilyBudget (U V Q Cgeo D Y d A E : ℝ) : ℝ :=
  (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) *
    classicalGain (U * V) V Cgeo) * Real.sqrt (2 * D ^ 2 * U * A) *
      Real.sqrt ((Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * E)

theorem sameSign_coprime_geometry_bound {U V P Q Cgeo D Y d : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hd : 0 ≤ d)
    (I J : Finset ℕ) (a : ℕ → ℂ) (b : coprimeDyadicPairs U V → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hmP : ∀ m ∈ I, (m : ℝ) ≤ 2 * P) (hnQ : ∀ n ∈ J, (n : ℝ) ≤ 2 * Q)
    (hA : (∑ n ∈ I, ‖a n‖ ^ 2) ≤ 2 * P) :
    ‖sameSignSubfamilyGeometry hU hV (coprimeDyadicPairs U V) D I J a b hm hn
      g (zero_lt_one.trans_le hY)‖ ≤
      1600 * d * D * U * Real.sqrt (V * P) *
        Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
          Real.sqrt (∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖ ^ 2) +
      spectralFamilyBudget U V Q Cgeo D Y d
        (∑ q : coprimeDyadicPairs U V,
          firstFamilyEnergy P ((U * V) ^ 2 / P) (natCarrier I) (natCoefficient a)
            (natCarrier_nonzero I hm) q)
        (∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖ ^ 2) := by
  have hholo := sameSignHolomorphicFamily_bound hU hV hP hQ hD hd
    (coprimeDyadicPairs U V) coprimeNormalizer I J a b hm hn g hg hmP hnQ hA
  apply le_of_tendsto (sameSign_coprime_trace hU hV I J a b hm hn g hY).norm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjR : (1 / 4 : ℝ) ≤ j := by
    have hh : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hs := family_cauchy (zero_lt_one.trans hU) hV hP hQ hD hd
    (natCarrier I) (natCarrier J) (natCoefficient a) (fun q => natCoefficient (b q))
    (natCarrier_nonzero I hm) (natCarrier_nonzero J hn) g hY hg hscale
    (natCarrier_length I hmP) (natCarrier_length J hnQ) true (j : ℝ) hjR
  simp only [natCoefficient_energy] at hs
  exact (norm_sub_le _ _).trans (add_le_add hholo hs)

theorem opposite_coprime_geometry_bound {U V P Q Cgeo D Y d : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hd : 0 ≤ d)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q) :
    ‖∑ q : coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      subfamilyOppositeGeometry hU hV (coprimeDyadicPairs U V) I J a b hm hn
        g (zero_lt_one.trans_le hY) q‖ ≤
      spectralFamilyBudget U V Q Cgeo D Y d
        (∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P ((U * V) ^ 2 / P) I a
          (fun m hmI => ne_of_lt (hm m hmI)) q)
        (∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖ ^ 2) := by
  apply le_of_tendsto (opposite_coprime_trace hU hV I J a b hm hn g hY).norm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  exact family_cauchy (zero_lt_one.trans hU) hV hP hQ hD hd I J a b
    (fun m hmI => ne_of_lt (hm m hmI)) (fun n hnJ => ne_of_gt (hn n hnJ))
    g hY hg hscale hnP hmQ false (j : ℝ) (by linarith)

theorem opposite_coprime_raw_geometry_bound {U V P Q Cgeo D Y d : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hd : 0 ≤ d)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q) :
    ‖∑ q : coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      subfamilyOppositeRawGeometry hU hV (coprimeDyadicPairs U V) I J a b hm hn
        g (zero_lt_one.trans_le hY) q‖ ≤
      2 * spectralFamilyBudget U V Q Cgeo D Y d
        (∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P ((U * V) ^ 2 / P) I a
          (fun m hmI => ne_of_lt (hm m hmI)) q)
        (∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖ ^ 2) := by
  let z : ℂ := ∑ q : coprimeDyadicPairs U V,
    ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      subfamilyOppositeGeometry hU hV (coprimeDyadicPairs U V) I J a b hm hn
        g (zero_lt_one.trans_le hY) q
  have hr : (∑ q : coprimeDyadicPairs U V,
      ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
        subfamilyOppositeRawGeometry hU hV (coprimeDyadicPairs U V) I J a b hm hn
          g (zero_lt_one.trans_le hY) q) = (Real.pi / 2 : ℝ) • z := by
    unfold subfamilyOppositeRawGeometry z subfamilyOppositeGeometry
    simp_rw [mixedOppositeRawGeometry_eq]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q _
    simp only [Complex.real_smul]
    ring
  rw [hr, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  exact (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four] : Real.pi / 2 ≤ 2)
    (norm_nonneg z)).trans (mul_le_mul_of_nonneg_left
      (opposite_coprime_geometry_bound hU hV hP hQ hD hd I J a b hm hn g hY hg
        hscale hnP hmQ) (by norm_num))

end

end Erdos287.ClassicalDI.CorrectedBound
