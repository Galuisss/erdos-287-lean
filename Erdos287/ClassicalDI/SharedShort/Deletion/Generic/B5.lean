import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.Start
namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic
open AffineDivisorMean
open scoped Classical
attribute [local irreducible] sieveDimension M0
/-- The actual B5 divisor-weight average, with every finite sum and affine factor retained. -/
theorem dispersion_divisor_abs_mean_M0 {ι : Type*} (J : Finset ι) (A : ι → ℕ) (B : ι → ℤ)
    (N Y : Bool → ℕ) (Mmax L U D H : ℕ) (a : ℤ)
    {x M S V F : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hH : H ≤ sieveDimension) (hJ : J.card ≤ sieveDimension)
    (hM : 0 ≤ M) (hS : 0 < S) (hV : 0 ≤ V)
    (hMbox : (Mmax : ℝ) ≤ 8 * M) (hUbox : (U : ℝ) ≤ 8 * S) (hLbox : S / 4 ≤ L)
    (hMupper : (Mmax : ℝ) ≤ x ^ 3) (hUupper : (U : ℝ) ≤ x ^ 3)
    (hVS : x ^ b5Tau / 16 ≤ V / S)
    (hNstart : ∀ b, V / 8 ≤ ((N b + 1 : ℕ) : ℝ))
    (hNend : ∀ b, V / 8 ≤ ((N b + Y b : ℕ) : ℝ))
    (hNupper : ∀ b, ((N b + Y b : ℕ) : ℝ) ≤ 8 * V)
    (hD : 1 ≤ D) (hF : 1 ≤ F) (hDF : (D : ℝ) ≤ F ^ 4)
    (hfixed : Real.log (100 * F * sieveDimension) ≤ (2 : ℝ) ^ (3 * sieveDimension ^ 6))
    (hA : ∀ j ∈ J, 0 < A j ∧ A j ≤ D)
    (hnonzero : ∀ b u s, u ∈ Finset.Icc 1 Mmax → s ∈ (Finset.Icc L U).filter (fun s => IsUnit (a : ZMod s)) →
      ∀ n ∈ dispersionProgression (N b) (Y b) u s a,
        ∀ j ∈ dispersionFactorSet J, dispersionValue A B u s a n j ≠ 0)
    (hupper : ∀ b u s, u ∈ Finset.Icc 1 Mmax → s ∈ (Finset.Icc L U).filter (fun s => IsUnit (a : ZMod s)) →
      ∀ n ∈ dispersionProgression (N b) (Y b) u s a,
        ∀ j ∈ dispersionFactorSet J, ((dispersionValue A B u s a n j).natAbs : ℝ) ≤ x ^ 3) :
    (∑ u ∈ Finset.Icc 1 Mmax, ∑ s ∈ (Finset.Icc L U).filter (fun s => IsUnit (a : ZMod s)),
      ∑ n₁ ∈ dispersionProgression (N false) (Y false) u s a,
      ∑ n₂ ∈ dispersionProgression (N true) (Y true) u s a,
        ((u.divisors.card : ℝ) * s.divisors.card *
          dispersionAbsColumnWeight J A B u s a n₁ * dispersionAbsColumnWeight J A B u s a n₂) ^ H) ≤
      (M * V ^ 2 / S) * Real.exp ((Real.log x) ^ (1 / 1000 : ℝ)) := by
  have hxlegacy := Threshold.legacy_quarter_le hx
  have hxpos := pos_of_M26_quarter_le hx
  have hlogx := log_ge_one_e24_of_quarter hx
  have hx2 : 2 ≤ x := by
    have hh := Real.exp_le_exp.mpr (show (1 : ℝ) ≤ Real.log x by linarith)
    rw [Real.exp_log hxpos] at hh
    have htwo := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hX : 2 ≤ x ^ 3 := by
    have hh := pow_le_pow_right₀ (show 1 ≤ x by linarith) (by norm_num : 1 ≤ 3)
    exact hx2.trans (by simpa only [pow_one] using hh)
  have hLpos : 0 < L := by
    have hh : (0 : ℝ) < L := by linarith
    exact_mod_cast hh
  have hsp (s : ℕ) (hs : s ∈ Finset.Icc L U) : 0 < s := lt_of_lt_of_le hLpos (Finset.mem_Icc.mp hs).1
  have hsupper (s : ℕ) (hs : s ∈ Finset.Icc L U) : (s : ℝ) ≤ 8 * S :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hs).2).trans hUbox
  let m := ProgressionDivisors.groupingOrder b5Alpha
  let j := 2 + J.card
  let t := (m * (H * j) + 1) * j
  let p := H + 2 * t
  let K := 2 * ((2 : ℝ) ^ (1 + 4 * (H * j : ℕ) / b5Alpha) *
    (1 + Real.log (x ^ 3)) ^ (2 ^ (m * (H * j))))
  have hraw := dispersion_divisor_abs_mean J A B N Y Mmax L U D m H a hX
    (by norm_num [b5Alpha]) (by norm_num [b5Alpha]) (ProgressionDivisors.groupingOrder_gt b5Alpha)
    hLpos hV hMupper hUupper hD hA
    (fun b s hs => b5_column_start (N b) s hxlegacy hS (hsupper s hs) hVS (hNstart b))
    (fun b s hs => b5_column_density (N b) (Y b) s (hsp s hs) hxlegacy
      (by positivity : 0 ≤ x ^ 3) le_rfl hS (hsupper s hs) hVS (hNend b))
    hNupper hnonzero hupper
  have hdyadic : (2 : ℝ) ^ (1024 * sieveDimension ^ 8 - 3) ≤ Real.log x :=
    Threshold.two_pow_le_log_of_quarter_le (by
      have hh := Threshold.dimension_threshold_exponent_le
      have hp : 0 < sieveDimension ^ 8 := pow_pos sieveDimension_pos _
      omega) hx
  have hj : j ≤ 2 * sieveDimension := by dsimp [j]; have := Threshold.dimension_ge_26; omega
  have hlogX : Real.log (x ^ 3) ≤ 3 * Real.log x := by rw [Real.log_pow]; norm_num
  have hbudget : 65536 * K ^ 2 * (D : ℝ) ^ (2 * t) *
      (1 + Real.log (x ^ 3)) ^ (2 * 2 ^ p) ≤ Real.exp ((Real.log x) ^ (1 / 1000 : ℝ)) :=
    by
      have hh := b5_polynomial_budget_abs sieveDimension m H j D Threshold.dimension_ge_26 (b5_groupingOrder_le_dimension.trans Threshold.dimension_ge_legacy) hH hj hD
        (by norm_num [b5Alpha]) (ProgressionDivisors.groupingOrder_gt b5Alpha) hF hDF hX hlogX hdyadic hfixed
      convert hh using 1
      dsimp [K]
      ring
  have hscale := two_column_scale_factor Mmax L U hM hS hV hMbox hUbox hLbox
  have hfactor : 0 ≤ K ^ 2 * (D : ℝ) ^ (2 * t) * (1 + Real.log (x ^ 3)) ^ (2 * 2 ^ p) := by
    have hh := Real.log_nonneg (show 1 ≤ x ^ 3 by linarith)
    positivity
  calc
    _ ≤ (64 * V ^ 2 * K ^ 2 * (D : ℝ) ^ (2 * t)) *
        (((Mmax : ℝ) * U) / (L : ℝ) ^ 2) * (1 + Real.log (x ^ 3)) ^ (2 * 2 ^ p) := hraw
    _ = (64 * V ^ 2 * (((Mmax : ℝ) * U) / (L : ℝ) ^ 2)) *
        (K ^ 2 * (D : ℝ) ^ (2 * t) * (1 + Real.log (x ^ 3)) ^ (2 * 2 ^ p)) := by ring
    _ ≤ (65536 * (M * V ^ 2 / S)) *
        (K ^ 2 * (D : ℝ) ^ (2 * t) * (1 + Real.log (x ^ 3)) ^ (2 * 2 ^ p)) :=
      mul_le_mul_of_nonneg_right hscale hfactor
    _ = (M * V ^ 2 / S) *
        (65536 * K ^ 2 * (D : ℝ) ^ (2 * t) * (1 + Real.log (x ^ 3)) ^ (2 * 2 ^ p)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (by positivity)

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
