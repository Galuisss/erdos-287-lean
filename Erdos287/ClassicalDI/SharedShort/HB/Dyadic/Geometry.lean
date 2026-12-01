import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.Support
import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.FactorData
import Erdos287.ClassicalDI.Dispersion.GammaGeometry
import Erdos287.RootDistributionReduction.TypeIIGeometry

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem dyadic_long_support (Y a u : ℕ) (hu : u ∈ dyadicSlice (Icc 1 Y) a) :
    (2 : ℝ) ^ a ≤ u ∧ (u : ℝ) ≤ 2 * (2 : ℝ) ^ a := by
  have hh := dyadicSlice_subset_interval (fun v hv => (mem_Icc.mp hv).1) a hu
  constructor
  · exact_mod_cast (mem_Ico.mp hh).1
  · exact_mod_cast (by simpa only [pow_succ, mul_comm] using (mem_Ico.mp hh).2.le)

/-- The new marked scale and the original Type II HB selection give genuine short lengths. -/
theorem hb_typeII_inner_power_bounds_M0 {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {Prime : Finset ℕ} {block j b v : ℕ}
    (hNx : N ≤ (Erdos287.FactorableUpper.dyadicUpper block : ℝ))
    (hxN : (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ≤ N ^ (1 + 2 * IntervalMean.v))
    {sigma : ℝ} (hsigma : 7 / 24 ≤ sigma) (hsigma' : sigma ≤ 301 / 1000)
    (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ activeFactorBoxes Prime block j) (hII : ¬hbBoxTypeI sigma block j box)
    (hv : hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection sigma block j box) v ≠ 0)
    (hvb : v ∈ Ico (2 ^ b) (2 ^ (b + 1))) :
    N ^ (2 / 25 : ℝ) ≤ (2 : ℝ) ^ b ∧ (v : ℝ) ≤ N ^ (3 / 10 : ℝ) := by
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hconst : (512 : ℝ) ≤ N ^ (1 / 1000 : ℝ) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) (Dispersion.hundred_le_omega_power hN) 2
    rw [← Real.rpow_mul_natCast (Threshold.pos_of_quarter_le hN).le] at hp
    exact ((by norm_num : (512 : ℝ) ≤ 100 ^ (2 : ℕ)).trans hp).trans
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hxhi := hxN.trans (Real.rpow_le_rpow_of_exponent_le hN1
    (by norm_num [IntervalMean.v] : 1 + 2 * IntervalMean.v ≤ 101 / 100))
  have herr := Dispersion.hbBoxGroupingError_M0 (hN.trans hNx) hj hj4 (dyadicHBCutoff block)
  have herr' : boxGroupingError (Erdos287.FactorableUpper.dyadicUpper block)
      (HeathBrown.factors (dyadicHBCutoff block) j).length ≤ 1 / 1000000 :=
    herr.trans (by norm_num [Payment.dyadicSlack])
  obtain ⟨nu, hlo, hhi, hvlo, hvhi⟩ := hb_typeII_inner_lengths hsigma hj hj4 hbox hII hv
  apply typeII_inner_power_bounds hN1 hNx hxhi hconst hsigma' herr' hlo hhi hvlo hvhi
  · exact_mod_cast (mem_Ico.mp hvb).1
  · exact_mod_cast (by simpa only [pow_succ, mul_comm] using (mem_Ico.mp hvb).2.le)

theorem hb_short_exp_scales {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {b v : ℕ}
    (hlo : N ^ (3 / 40 : ℝ) ≤ (2 : ℝ) ^ b) (hhi : (v : ℝ) ≤ N ^ (3 / 10 : ℝ))
    (hvb : v ∈ Ico (2 ^ b) (2 ^ (b + 1))) :
    Real.exp (Real.log N / 15) ≤ (2 : ℝ) ^ b ∧
      (2 : ℝ) ^ b ≤ Real.exp (Real.log N / 3) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have he (r : ℝ) : N ^ (1 / r) = Real.exp (Real.log N / r) := by
    rw [Real.rpow_def_of_pos hN0]
    congr 1
    ring
  constructor
  · rw [← he]
    exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 15 : ℝ) ≤ 3 / 40)).trans hlo
  · rw [← he]
    exact (show (2 : ℝ) ^ b ≤ v by exact_mod_cast (mem_Ico.mp hvb).1).trans
      (hhi.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (3 / 10 : ℝ) ≤ 1 / 3)))

/-- The actual product support gives the long-length hypotheses for the complete mixed terms. -/
theorem hb_long_mixed_geometry {N M V u v Y : ℝ}
    (hN : 1 ≤ N) (hM : 0 ≤ M) (hV : 0 ≤ V) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hMu : M ≤ u) (huM : u ≤ 2 * M) (hVv : V ≤ v)
    (hvN : v ≤ N ^ (3 / 10 : ℝ)) (hlo : N ≤ u * v) (hhi : u * v ≤ Y) :
    N ^ (2 / 3 : ℝ) / 10 ≤ M ∧ M * V ≤ Y ∧ 4 * M * V ≤ 10 * Y := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hnp : 0 < N ^ (3 / 10 : ℝ) := Real.rpow_pos_of_pos hN0 _
  have hmain : N ≤ 2 * M * N ^ (3 / 10 : ℝ) :=
    hlo.trans (mul_le_mul huM hvN hv (by positivity))
  have hlong : N ^ (7 / 10 : ℝ) ≤ 2 * M := by
    apply (mul_le_mul_iff_left₀ hnp).mp
    convert hmain using 1
    rw [← Real.rpow_add hN0]
    norm_num
  have hsmall := Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (2 / 3 : ℝ) ≤ 7 / 10)
  have hMV : M * V ≤ Y := (mul_le_mul hMu hVv hV hu).trans hhi
  have hY : 0 ≤ Y := (mul_nonneg hM hV).trans hMV
  exact ⟨by linarith only [hlong, hsmall, hM], hMV, by nlinarith only [hMV, hY]⟩

end
end Erdos287.ClassicalDI.SharedShort.HB
