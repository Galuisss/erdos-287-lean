import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.JointPoissonZero
import Erdos287.RootDistributionReduction.CutoffLogDerivatives

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26

theorem sharedShort_joint_zero_scale_sq {Z k card D T E b Q R V : ℝ}
    (hk : 0 ≤ k) (hcard : 0 ≤ card) (hD : 0 ≤ D) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hb : 1 ≤ b) (hQ : 1 ≤ Q) (hR : 0 ≤ R) (hV : 1 ≤ V)
    (hz : Z ^ 2 ≤ k * card * D ^ 2 * T * E)
    (hc : card ≤ 2 * b * Q * V ^ 2) (hDR : D ≤ b * R) (hTW : T ≤ b ^ 2 * Q ^ 2 * V ^ 2) :
    Z ^ 2 ≤ 2 * k * b ^ 5 * Q ^ 4 * R ^ 2 * V ^ 5 * E := by
  calc
    _ ≤ k * (2 * b * Q * V ^ 2) * (b * R) ^ 2 * (b ^ 2 * Q ^ 2 * V ^ 2) * E := by
      apply hz.trans
      gcongr
    _ = 2 * k * b ^ 5 * Q ^ 3 * R ^ 2 * V ^ 4 * E := by ring
    _ ≤ (2 * k * b ^ 5 * Q ^ 3 * R ^ 2 * V ^ 4 * E) * (Q * V) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hQ hV)
    _ = _ := by ring

theorem sharedShort_joint_zero_scale_sq_M26 {N Z card D T E b Q R V : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hcard : 0 ≤ card) (hD : 0 ≤ D) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hb : 1 ≤ b) (hbN : b ≤ N ^ DITail.omega) (hQ : 1 ≤ Q) (hR : 0 ≤ R) (hV : 1 ≤ V)
    (hz : Z ^ 2 ≤ N ^ DITail.omega * card * D ^ 2 * T * E)
    (hc : card ≤ 2 * b * Q * V ^ 2) (hDR : D ≤ b * R) (hTW : T ≤ b ^ 2 * Q ^ 2 * V ^ 2) :
    Z ^ 2 ≤ N ^ (7 * DITail.omega) * Q ^ 4 * R ^ 2 * V ^ 5 * E := by
  have hN0 := pos_of_M26_quarter_le hN
  have hb0 : 0 ≤ b := (by norm_num : (0 : ℝ) ≤ 1).trans hb
  have hb5 : b ^ (5 : ℕ) ≤ N ^ (5 * DITail.omega) := by
    apply (pow_le_pow_left₀ hb0 hbN 5).trans_eq
    rw [← Real.rpow_mul_natCast hN0.le]
    congr 1 <;> norm_num <;> ring
  have htwo : (2 : ℝ) ≤ N ^ DITail.omega :=
    (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans (fixed_large_log_derivative_constant_M26 hN)
  have hcost : 2 * N ^ DITail.omega * b ^ (5 : ℕ) ≤ N ^ (7 * DITail.omega) := by
    apply (mul_le_mul (mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hN0.le _)) hb5
      (pow_nonneg hb0 5) (by positivity)).trans_eq
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    congr 1
    ring
  exact (sharedShort_joint_zero_scale_sq (Real.rpow_nonneg hN0.le _) hcard hD hT hE hb hQ hR hV hz hc hDR hTW).trans
    (by gcongr)

end
end Erdos287.PairPrimeMoment
