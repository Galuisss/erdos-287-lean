import Erdos287.Vaughan
import BombieriVinogradov.Assembly.WeightedBombieriVinogradov.LargeConductors.Mean

/-! Explicit conductor-weighted Abel summation for the BV estimate. -/

namespace Erdos287

open BombieriVinogradov
open BombieriVinogradov.WeightedBombieriVinogradov

theorem primitive_conductor_cumulative_explicit {X : ℝ} (hX : 2 ≤ X)
    (Q k : ℕ) (hk : 1 ≤ k) (hkQ : k ≤ Q) :
    ∑ d ∈ Finset.Icc 1 k, nonprincipalPrimitiveConductorWeight X d ≤
      (200000 * Real.log (X * Q) ^ 3) *
        (X + X ^ (5 / 6 : ℝ) * k + X ^ (1 / 2 : ℝ) * (k : ℝ) ^ 2) := by
  have hLog := BombieriVinogradov.RealAnalysis.log_mul_nat_pow_le
    (show 1 ≤ X by linarith) hk hkQ 3
  have hScale : 0 ≤ 200000 *
      (X + X ^ (5 / 6 : ℝ) * k + X ^ (1 / 2 : ℝ) * (k : ℝ) ^ 2) := by positivity
  calc
    _ ≤ VaughanMeanValue.primitivePsiMean X k := sum_conductorWeight_le_primitivePsiMean X k
    _ ≤ 200000 * ((X + X ^ (5 / 6 : ℝ) * k + X ^ (1 / 2 : ℝ) * (k : ℝ) ^ 2) *
        Real.log (X * k) ^ 3) := vaughanMeanValue_explicit X k hX hk
    _ = (200000 * (X + X ^ (5 / 6 : ℝ) * k + X ^ (1 / 2 : ℝ) * (k : ℝ) ^ 2)) *
        Real.log (X * k) ^ 3 := by ring
    _ ≤ (200000 * (X + X ^ (5 / 6 : ℝ) * k + X ^ (1 / 2 : ℝ) * (k : ℝ) ^ 2)) *
        Real.log (X * Q) ^ 3 := mul_le_mul_of_nonneg_left hLog hScale
    _ = _ := by ring

theorem large_conductor_mean_explicit {X : ℝ} (hX : 2 ≤ X)
    (R Q : ℕ) (hR : 1 ≤ R) (hRQ : R ≤ Q) :
    ∑ d ∈ Finset.Ioc R Q, nonprincipalPrimitiveMaximalSum X d / (d.totient : ℝ) ≤
      (200000 * Real.log (X * Q) ^ 3) *
        (2 * X / R + X ^ (5 / 6 : ℝ) * (2 + Real.log Q) +
          2 * X ^ (1 / 2 : ℝ) * Q) := by
  have hScale : 0 ≤ 200000 * Real.log (X * Q) ^ 3 := by
    have hLog := BombieriVinogradov.RealAnalysis.log_mul_nat_nonneg
      (show 1 ≤ X by linarith) (hR.trans hRQ)
    positivity
  have hTail := BombieriVinogradov.RealAnalysis.sum_Ioc_div_le_of_scaled_quadratic_partial_sums
    (fun d => nonprincipalPrimitiveConductorWeight X d)
    (200000 * Real.log (X * Q) ^ 3) X (X ^ (5 / 6 : ℝ)) (X ^ (1 / 2 : ℝ))
    hScale (show 0 ≤ X by linarith) (by positivity) (by positivity)
    (fun d => nonprincipalPrimitiveConductorWeight_nonneg X d) hR hRQ
    (fun k hk hkQ => primitive_conductor_cumulative_explicit hX Q k hk hkQ)
  calc
    _ = ∑ d ∈ Finset.Ioc R Q, nonprincipalPrimitiveConductorWeight X d / (d : ℝ) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact (nonprincipalPrimitiveConductorWeight_div X
        (show 0 < d by have := (Finset.mem_Ioc.mp hd).1; omega)).symm
    _ ≤ _ := hTail

end Erdos287
