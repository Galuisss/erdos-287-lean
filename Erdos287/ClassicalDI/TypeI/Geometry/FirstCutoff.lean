import Erdos287.ClassicalDI.TypeI.Geometry.Shells
import Erdos287.ClassicalDI.Dispersion.GammaGeometry
import Erdos287.RootDistributionReduction.ModerateTypeI.PowerHeight

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

theorem firstUniformCutoff_bound {N x M Q θ ξ m : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hM : x ^ m ≤ M) (hQ : Q ≤ x ^ (θ + ξ + 2 * DITail.omega)) :
    typeIPowerHeight N M Q ≤
      x ^ (max 0 (θ + ξ - m) + 2 * typeISmoothingExponent + 4 * DITail.omega) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx0 := hN0.trans_le hNx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le.trans hNx
  have hM0 := (Real.rpow_pos_of_pos hx0 m).trans_le hM
  have h2 : (2 : ℝ) ≤ x ^ DITail.omega :=
    ((by norm_num : (2 : ℝ) ≤ 100).trans (Dispersion.hundred_le_omega_power hN)).trans
      (Real.rpow_le_rpow hN0.le hNx (by norm_num [DITail.omega]))
  have hratio : Q / M ≤ x ^ (θ + ξ - m + 2 * DITail.omega) := by
    calc
      _ ≤ x ^ (θ + ξ + 2 * DITail.omega) / M := div_le_div_of_nonneg_right hQ hM0.le
      _ ≤ x ^ (θ + ξ + 2 * DITail.omega) / x ^ m :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le _) (Real.rpow_pos_of_pos hx0 _) hM
      _ = _ := by
        rw [← Real.rpow_sub hx0]
        congr 1
        ring
  have hmax : max 1 (Q / M) ≤ x ^ (max 0 (θ + ξ - m) + 2 * DITail.omega) := by
    apply max_le
    · exact Real.one_le_rpow hx1 (add_nonneg (le_max_left 0 (θ + ξ - m)) (by norm_num [DITail.omega]))
    · exact hratio.trans (Real.rpow_le_rpow_of_exponent_le hx1
        (by have hb := le_max_right 0 (θ + ξ - m); linarith))
  have hp : N ^ (2 * typeISmoothingExponent + DITail.omega) ≤
      x ^ (2 * typeISmoothingExponent + DITail.omega) :=
    Real.rpow_le_rpow hN0.le hNx (by norm_num [typeISmoothingExponent, DITail.omega])
  unfold typeIPowerHeight
  change 2 * N ^ (2 * typeISmoothingExponent + DITail.omega) * _ ≤ _
  calc
    _ ≤ x ^ DITail.omega * x ^ (2 * typeISmoothingExponent + DITail.omega) *
        x ^ (max 0 (θ + ξ - m) + 2 * DITail.omega) :=
      mul_le_mul (mul_le_mul h2 hp (Real.rpow_nonneg hN0.le _) (by positivity)) hmax
        (le_trans zero_le_one (le_max_left _ _)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring

theorem firstDeterminantCap_bound {N x θ ξ ρ m A R R₀ H₀ M Q : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hA0 : 0 ≤ A) (hA : A ≤ x ^ DITail.omega) (hR₀ : 0 ≤ R₀)
    (hRphys : R₀ ≤ R) (hR : R ≤ x ^ (ρ + scaleSlack / 4))
    (hH₀ : 0 ≤ H₀) (hH : H₀ ≤ typeIPowerHeight N M Q)
    (hM : x ^ m ≤ M) (hQ : Q ≤ x ^ (θ + ξ + 2 * DITail.omega)) :
    4 * A * R₀ * H₀ ≤ x ^ (ρ + max 0 (θ + ξ - m) + scaleSlack / 2) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx0 := hN0.trans_le hNx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le.trans hNx
  have h4 : (4 : ℝ) ≤ x ^ DITail.omega :=
    ((by norm_num : (4 : ℝ) ≤ 100).trans (Dispersion.hundred_le_omega_power hN)).trans
      (Real.rpow_le_rpow hN0.le hNx (by norm_num [DITail.omega]))
  have hcut := hH.trans (firstUniformCutoff_bound hN hNx hM hQ)
  calc
    _ ≤ x ^ DITail.omega * x ^ DITail.omega * x ^ (ρ + scaleSlack / 4) *
        x ^ (max 0 (θ + ξ - m) + 2 * typeISmoothingExponent + 4 * DITail.omega) := by
      exact mul_le_mul
        (mul_le_mul (mul_le_mul h4 hA hA0 (by positivity)) (hRphys.trans hR) hR₀ (by positivity))
        hcut hH₀ (by positivity)
    _ = x ^ (ρ + max 0 (θ + ξ - m) + scaleSlack / 4 +
        2 * typeISmoothingExponent + 6 * DITail.omega) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1
      (by norm_num [scaleSlack, Payment.dyadicSlack, typeISmoothingExponent, DITail.omega]; linarith)

end
end Erdos287.ClassicalDI.TypeI
