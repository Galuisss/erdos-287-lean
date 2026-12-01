import Erdos287.LinearSieve.RosserFiniteStep

open Finset
open scoped Classical

namespace Erdos287.LinearSieve

theorem linearSieveInitialConstant_le_nine : linearSieveInitialConstant ≤ 9 := by
  have h := (upperContinuousError_bounds 3 (by norm_num)).2
  norm_num at h
  unfold linearSieveInitialConstant
  linarith

theorem nat_pow_lt_of_lt_sieveParameter (D t : ℝ) (n : ℕ)
    (hD : 0 < D) (ht : 1 < t) (hs : (n : ℝ) < sieveParameter D t) : t ^ n < D := by
  have hl := (lt_div_iff₀ (Real.log_pos ht)).mp hs
  have hln : Real.log (t ^ n) < Real.log D := by
    rw [Real.log_pow]
    exact hl
  exact (Real.log_lt_log_iff (pow_pos (by linarith) n) hD).mp hln

theorem sieveParameter_le_of_level_le_pow (D t : ℝ) (n : ℕ)
    (hD : 0 < D) (ht : 1 < t) (hlevel : D ≤ t ^ n) :
    sieveParameter D t ≤ n := by
  have hl := Real.log_le_log hD hlevel
  rw [Real.log_pow] at hl
  exact (div_le_iff₀ (Real.log_pos ht)).mpr hl

theorem rosserRelativeDefect_eq_zero_of_no_primes (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (z : ℕ) (upper : Bool) (D : ℝ)
    (hactive : ¬(upper = false ∧ D ≤ (z : ℝ) ^ 2))
    (habsent : ∀ p ∈ P, z ≤ p) : rosserRelativeDefect P z upper D = 0 := by
  rw [rosserRelativeDefect_recursion P hP hodd, if_neg hactive]
  apply sum_eq_zero
  intro p _
  have hp : (p : ℕ) ∉ P := by
    intro hp
    have := habsent p hp
    exact (not_le_of_gt p.isLt) this
  simp [hp]

/-- The small-prime support convention makes this exact even when the
cutoff is an integer. -/
theorem rosserRelativeDefect_eq_zero_of_cutoff (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (a : ℝ) (hsupport : ∀ p ∈ P, 2 * a ≤ p)
    (z : ℕ) (hz : (z : ℝ) ≤ 2 * a) (upper : Bool) (D : ℝ)
    (hactive : ¬(upper = false ∧ D ≤ (z : ℝ) ^ 2)) :
    rosserRelativeDefect P z upper D = 0 := by
  apply rosserRelativeDefect_eq_zero_of_no_primes P hP hodd z upper D hactive
  intro p hp
  exact_mod_cast (hz.trans (hsupport p hp))

/-- Numerator at the strict cube cutoff: the rounding and local prime
summation errors are entirely explicit. -/
theorem rosser_cube_numerator_bound (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (a : ℝ) (ha : 2 ≤ a) (hsupport : ∀ p ∈ P, 2 * a ≤ p)
    (hlog : 2048 ≤ Real.log (⌊a⌋₊ : ℝ))
    (D B e : ℝ) (hD : 1 < D) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hlevel : Real.log D / Real.log a ≤ B)
    (hm : a ≤ rosserCubeCutoff D)
    (hmajor : ∀ p ∈ Ioc ⌊a⌋₊ (rosserCubeCutoff D), p ∈ P →
      rosserRelativeDefect P p false (D / p) ≤
        lowerContinuousError (sieveParameter D p - 1) + e) :
    sieveParameter D (rosserCubeCutoff D) *
        (1 + rosserRelativeDefect P (rosserCubeCutoff D + 1) true D) ≤
      linearSieveInitialConstant + 200000 / Real.log a + 8 * B * e := by
  let m := rosserCubeCutoff D
  have hm2 : 2 ≤ m := by exact_mod_cast (ha.trans hm)
  have hma : a ≤ (m : ℝ) := hm
  have ham : ∀ p ∈ P, a < (p : ℝ) := by
    intro p hp
    linarith [hsupport p hp]
  have ht := sieveParameter_rosserCubeCutoff_gt_three D hD hm2
  have hstep := rosserRelativeDefect_smooth_upper_bound P hP hodd a ha ham m hma
    D e hD he hlog ht hmajor
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlm : Real.log a ≤ Real.log (m : ℝ) := Real.log_le_log (by linarith) hma
  have hla2048 : 2048 ≤ Real.log a := hlog.trans (log_floor_cutoff_bounds a ha).2.1
  have hgap := (sieveParameter_rosserCubeCutoff_gap D hD hm2).2
  change sieveParameter D m - 3 ≤ 3 / ((m : ℝ) * Real.log m) at hgap
  have hden : Real.log a ≤ (m : ℝ) * Real.log m := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith
  have hg : sieveParameter D m - 3 ≤ 3 / Real.log a :=
    hgap.trans (div_le_div_of_nonneg_left (by norm_num) hla hden)
  have ht4 : sieveParameter D m ≤ 4 := by
    have hh : (3 : ℝ) / Real.log a ≤ 1 := (div_le_one hla).mpr (by linarith)
    linarith
  have hlogmD : Real.log (m : ℝ) ≤ Real.log D := by
    have hc := (rosserCubeCutoff_cube_bounds D (by linarith)).1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hmpow : (m : ℝ) ≤ (m : ℝ) ^ 3 := by nlinarith [sq_nonneg ((m : ℝ) - 1)]
    exact Real.log_le_log hm0 (hmpow.trans hc.le)
  have hratio : Real.log (m : ℝ) / Real.log a ≤ B :=
    (div_le_div_of_nonneg_right hlogmD hla.le).trans hlevel
  have hw := weighted_upperFunction_le_initial_add (sieveParameter D m) ht.le
  change sieveParameter D m * (1 + upperContinuousError (sieveParameter D m)) ≤
    linearSieveInitialConstant + (sieveParameter D m - 3) at hw
  have hlocal : 0 ≤ 32768 / Real.log a + e * (2 * (Real.log m / Real.log a)) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_left (add_le_add (show (1 : ℝ) ≤ 1 from le_rfl) hstep) (by linarith : 0 ≤ sieveParameter D m)
  have herr : sieveParameter D m *
      (32768 / Real.log a + e * (2 * (Real.log m / Real.log a))) ≤
      4 * (32768 / Real.log a + e * (2 * B)) := by
    apply mul_le_mul ht4 _ hlocal (by norm_num)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hratio (by norm_num)) he)
  calc
    _ ≤ linearSieveInitialConstant + (sieveParameter D m - 3) +
        sieveParameter D m * (32768 / Real.log a + e * (2 * (Real.log m / Real.log a))) := by
      nlinarith [hmul]
    _ ≤ linearSieveInitialConstant + 3 / Real.log a +
        4 * (32768 / Real.log a + e * (2 * B)) := add_le_add (add_le_add le_rfl hg) herr
    _ ≤ _ := by
      simp only [div_eq_mul_inv]
      nlinarith [inv_nonneg.mpr hla.le]

/-- The whole initial upper interval follows from the finite cube step.
The cutoff is raised above `a` only through a prime-free interval. -/
theorem rosser_initial_upper_bound (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (a : ℝ) (ha : 2 ≤ a) (hsupport : ∀ p ∈ P, 2 * a ≤ p)
    (hlog : 2048 ≤ Real.log (⌊a⌋₊ : ℝ))
    (D B e : ℝ) (hD : 1 < D) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hlevel : Real.log D / Real.log a ≤ B)
    (z : ℕ) (haz : a ≤ z)
    (hs : 1 < sieveParameter D (z + 1)) (hs3 : sieveParameter D (z + 1) ≤ 3)
    (hmajor : ∀ p ∈ Ioc ⌊a⌋₊ (rosserCubeCutoff D), p ∈ P →
      rosserRelativeDefect P p false (D / p) ≤
        lowerContinuousError (sieveParameter D p - 1) + e) :
    rosserRelativeDefect P (z + 1) true D ≤
      upperContinuousError (sieveParameter D (z + 1)) + 1000000 / Real.log a + 16 * B * e := by
  let m := rosserCubeCutoff D
  let c := max m ⌈a⌉₊
  let E : ℝ := 200000 / Real.log a + 8 * B * e
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hla2048 : 2048 ≤ Real.log a := hlog.trans (log_floor_cutoff_bounds a ha).2.1
  have hac : a ≤ (c : ℝ) := (Nat.le_ceil a).trans (by exact_mod_cast le_max_right m ⌈a⌉₊)
  have hc2 : 2 ≤ c := by exact_mod_cast (ha.trans hac)
  have hc1 : (1 : ℝ) < c := by exact_mod_cast (show 1 < c by omega)
  have hlc : Real.log a ≤ Real.log (c : ℝ) := Real.log_le_log (by linarith) hac
  have hcm : m ≤ c := le_max_left _ _
  have hmz : m ≤ z := by
    by_contra h
    have hzm : z + 1 ≤ m := by omega
    have hzmR : ((z + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hzm
    have hz2 : 2 ≤ z := by exact_mod_cast (ha.trans haz)
    have hm2 : 2 ≤ rosserCubeCutoff D := by change 2 ≤ m; omega
    have ht := sieveParameter_rosserCubeCutoff_gt_three D hD hm2
    have hz1 : (1 : ℝ) < (z + 1 : ℕ) := by push_cast; linarith
    have ht' := sieveParameter_antitone hD hz1 (by change (1 : ℝ) < m; exact_mod_cast (show 1 < m by omega)) hzmR
    change 3 < sieveParameter D m at ht
    push_cast at ht'
    linarith
  have hcz : c ≤ z := max_le hmz (Nat.ceil_le.mpr haz)
  have hcube : D ≤ ((c + 1 : ℕ) : ℝ) ^ 3 :=
    (rosserCubeCutoff_cube_bounds D (by linarith)).2.trans (by
      have : ((m + 1 : ℕ) : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hcm 1
      gcongr)
  have hnum : sieveParameter D c * (1 + rosserRelativeDefect P (c + 1) true D) ≤
      linearSieveInitialConstant + E := by
    by_cases hmc : m = c
    · have hm : a ≤ rosserCubeCutoff D := by change a ≤ (m : ℝ); simpa [hmc] using hac
      simpa only [← hmc, E, add_assoc] using
        rosser_cube_numerator_bound P hP hodd a ha hsupport hlog D B e hD hB he hlevel hm hmajor
    · have hmclt : m < c := lt_of_le_of_ne hcm hmc
      have hceq : c = ⌈a⌉₊ := by
        dsimp [c] at *
        omega
      have hsmall : ((c + 1 : ℕ) : ℝ) ≤ 2 * a := by
        have hcceil : (c : ℝ) < a + 1 := by rw [hceq]; exact Nat.ceil_lt_add_one (by linarith)
        push_cast
        linarith
      have hz := rosserRelativeDefect_eq_zero_of_cutoff P hP hodd a hsupport
        (c + 1) hsmall true D (by simp)
      rw [hz, add_zero, mul_one]
      have hcubec : D ≤ (c : ℝ) ^ 3 :=
        (rosserCubeCutoff_cube_bounds D (by linarith)).2.trans (by
          have : ((m + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast (show m + 1 ≤ c by omega)
          gcongr)
      have ht := sieveParameter_le_of_level_le_pow D c 3 (by linarith) hc1 hcubec
      norm_num only [Nat.cast_ofNat] at ht
      linarith [linearSieveInitialConstant_ge_three]
  have hc16 : 16 ≤ c := by
    have h0 := Real.log_le_self (Nat.cast_nonneg ⌊a⌋₊)
    have haf : (⌊a⌋₊ : ℝ) ≤ c := (Nat.floor_le (by linarith)).trans hac
    exact_mod_cast (show (16 : ℝ) ≤ c by linarith)
  have hlc160 : 160 ≤ Real.log (c : ℝ) := by
    have := (log_floor_cutoff_bounds a ha).2.1
    linarith
  have hr := primeDensity_ratio_le_176 P hP hodd hc16 hlc160 hcz
  have hz1 : (1 : ℝ) < (z + 1 : ℕ) := by push_cast; linarith
  have hlogz : Real.log (z : ℝ) ≤ Real.log ((z + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by push_cast; linarith)
  have hr' : sieveProduct P primeDensity (c + 1) / sieveProduct P primeDensity (z + 1) ≤
      (1 + 176 / Real.log c) *
        (sieveParameter D c / sieveParameter D (z + 1)) := by
    have heq : Real.log ((z + 1 : ℕ) : ℝ) / Real.log c =
        sieveParameter D c / sieveParameter D (z + 1) := by
      unfold sieveParameter
      push_cast
      field_simp [(Real.log_pos hD).ne']
    apply hr.trans
    rw [← heq]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogz (Real.log_pos hc1).le)
      (by positivity)
  have hs0 : 0 < sieveParameter D (z + 1) := by linarith
  have hroot0 : 0 ≤ 1 + rosserRelativeDefect P (c + 1) true D := by
    linarith [rosserRelativeDefect_nonneg P hP hodd (c + 1) true D]
  have hstart : rosserRelativeDefect P (z + 1) true D ≤
      (1 + 176 / Real.log c) / sieveParameter D (z + 1) *
        (linearSieveInitialConstant + E) - 1 := by
    rw [rosserRelativeDefect_upper_transport_of_cube P hP hodd c z hcz D hcube]
    have h1 := mul_le_mul_of_nonneg_right hr' hroot0
    have h2 := mul_le_mul_of_nonneg_left hnum
      (div_nonneg (by positivity : 0 ≤ 1 + 176 / Real.log c) hs0.le)
    have h1' : sieveProduct P primeDensity (c + 1) / sieveProduct P primeDensity (z + 1) *
        (1 + rosserRelativeDefect P (c + 1) true D) ≤
        (1 + 176 / Real.log c) / sieveParameter D (z + 1) *
          (sieveParameter D c * (1 + rosserRelativeDefect P (c + 1) true D)) := by
      convert h1 using 1 <;> ring
    exact sub_le_sub_right (h1'.trans h2) 1
  have hrsmall : 176 / Real.log c ≤ 176 / Real.log a :=
    div_le_div_of_nonneg_left (by norm_num) hla hlc
  have hr1 : 176 / Real.log c ≤ 1 :=
    (div_le_one (Real.log_pos hc1)).mpr (by linarith)
  have hC0 : 0 ≤ linearSieveInitialConstant := by linarith [linearSieveInitialConstant_ge_three]
  have hcorr : (176 / Real.log c) * linearSieveInitialConstant +
      (1 + 176 / Real.log c) * E ≤ 1584 / Real.log a + 2 * E := by
    have h1 := mul_le_mul hrsmall linearSieveInitialConstant_le_nine hC0
      (by positivity : (0 : ℝ) ≤ 176 / Real.log a)
    have h2 := mul_le_mul_of_nonneg_right (show 1 + 176 / Real.log c ≤ 2 by linarith) hE
    simp only [div_eq_mul_inv] at h1 h2 ⊢
    nlinarith
  have hcorr0 : 0 ≤ (176 / Real.log c) * linearSieveInitialConstant +
      (1 + 176 / Real.log c) * E := by positivity
  have hdivide : ((176 / Real.log c) * linearSieveInitialConstant +
      (1 + 176 / Real.log c) * E) / sieveParameter D (z + 1) ≤
      1584 / Real.log a + 2 * E :=
    (div_le_self hcorr0 hs.le).trans hcorr
  rw [upperContinuousError_initial _ hs hs3]
  have hexpand : (1 + 176 / Real.log c) / sieveParameter D (z + 1) *
      (linearSieveInitialConstant + E) - 1 =
      linearSieveInitialConstant / sieveParameter D (z + 1) - 1 +
        ((176 / Real.log c) * linearSieveInitialConstant +
          (1 + 176 / Real.log c) * E) / sieveParameter D (z + 1) := by ring
  rw [hexpand] at hstart
  have hh := hstart.trans (add_le_add le_rfl hdivide)
  dsimp [E] at hh
  simp only [div_eq_mul_inv] at hh ⊢
  nlinarith [inv_nonneg.mpr hla.le]

end Erdos287.LinearSieve
