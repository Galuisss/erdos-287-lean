import Erdos287.LinearSieve.RosserFiniteCalibration

open Finset
open scoped Classical

namespace Erdos287.LinearSieve

/-- A fixed numerical allowance for each possible Rosser string length. -/
noncomputable def finiteRosserError (a : ℝ) (n : ℕ) : ℝ :=
  ((10 : ℝ) ^ 30) ^ (n + 1) / Real.log a

theorem finiteRosserError_nonneg (a : ℝ) (ha : 1 < a) (n : ℕ) :
    0 ≤ finiteRosserError a n := by
  unfold finiteRosserError
  exact div_nonneg (by positivity) (Real.log_pos ha).le

theorem finiteRosserError_step (a : ℝ) (ha : 1 < a) (n : ℕ) :
    1000000 / Real.log a + 16 * (10 ^ 18 : ℝ) * finiteRosserError a n ≤
      finiteRosserError a (n + 1) := by
  have hp : (1 : ℝ) ≤ ((10 : ℝ) ^ 30) ^ (n + 1) := one_le_pow₀ (by norm_num)
  unfold finiteRosserError
  rw [show n + 1 + 1 = (n + 1) + 1 from rfl, pow_succ]
  calc
    _ = (1000000 + 16 * (10 ^ 18 : ℝ) * ((10 : ℝ) ^ 30) ^ (n + 1)) /
        Real.log a := by ring
    _ ≤ (((10 : ℝ) ^ 30) ^ (n + 1) * (10 : ℝ) ^ 30) / Real.log a := by
      apply div_le_div_of_nonneg_right _ (Real.log_pos ha).le
      norm_num at hp ⊢
      nlinarith

theorem level_le_pow_of_sieveParameter_le (D t : ℝ) (n : ℕ)
    (hD : 0 < D) (ht : 1 < t) (hs : sieveParameter D t ≤ n) : D ≤ t ^ n := by
  have hl := (div_le_iff₀ (Real.log_pos ht)).mp hs
  have hln : Real.log D ≤ Real.log (t ^ n) := by rw [Real.log_pow]; exact hl
  exact (Real.log_le_log_iff hD (pow_pos (by linarith) n)).mp hln

theorem lt_sieveParameter_of_nat_pow_lt (D t : ℝ) (n : ℕ)
    (ht : 1 < t) (hlevel : t ^ n < D) : (n : ℝ) < sieveParameter D t := by
  have hpos : 0 < t ^ n := pow_pos (by linarith) n
  have hl := Real.log_lt_log hpos hlevel
  rw [Real.log_pow] at hl
  exact (lt_div_iff₀ (Real.log_pos ht)).mpr hl

/-- Every actual finite recursion state is controlled by the constructed
continuous sieve error. The induction is on the level in powers of the
smallest prime scale, and stops after at most `10^18` steps. -/
theorem finite_rosser_relative_bound (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (a : ℝ) (ha : 2 ≤ a) (hsupport : ∀ p ∈ P, 2 * a ≤ p)
    (hlog : 2048 ≤ Real.log (⌊a⌋₊ : ℝ)) :
    ∀ n : ℕ, n ≤ 10 ^ 18 → ∀ D : ℝ, 1 < D → D ≤ a ^ n →
      (∀ Z : ℕ, 2 ≤ Z → 1 < sieveParameter D Z →
        rosserRelativeDefect P Z true D ≤ upperContinuousError (sieveParameter D Z) +
          finiteRosserError a n) ∧
      (∀ Z : ℕ, 2 ≤ Z → 2 ≤ sieveParameter D Z →
        rosserRelativeDefect P Z false D ≤ lowerContinuousError (sieveParameter D Z) +
          finiteRosserError a n) := by
  intro n
  induction n with
  | zero =>
    intro hn D hD hlevel
    simp only [pow_zero] at hlevel
    linarith
  | succ n ih =>
    intro hn D hD hlevel
    have hn' : n ≤ 10 ^ 18 := by omega
    have ha1 : 1 < a := by linarith
    have hla : 0 < Real.log a := Real.log_pos ha1
    have he : 0 ≤ finiteRosserError a n := finiteRosserError_nonneg a ha1 n
    have he' : 0 ≤ finiteRosserError a (n + 1) := finiteRosserError_nonneg a ha1 (n + 1)
    have ham : ∀ p ∈ P, a < (p : ℝ) := by intro p hp; linarith [hsupport p hp]
    have hLB : Real.log D / Real.log a ≤ (10 ^ 18 : ℝ) := by
      have hl := Real.log_le_log (by linarith : 0 < D) hlevel
      rw [Real.log_pow] at hl
      have hl' : Real.log D / Real.log a ≤ ((n + 1 : ℕ) : ℝ) :=
        (div_le_iff₀ hla).mpr hl
      exact hl'.trans (by exact_mod_cast hn)
    have hrec (p : ℕ) (hpP : p ∈ P) (hsp : 1 < sieveParameter D p) :
        (∀ Z : ℕ, 2 ≤ Z → 1 < sieveParameter (D / p) Z →
          rosserRelativeDefect P Z true (D / p) ≤
            upperContinuousError (sieveParameter (D / p) Z) + finiteRosserError a n) ∧
        (∀ Z : ℕ, 2 ≤ Z → 2 ≤ sieveParameter (D / p) Z →
          rosserRelativeDefect P Z false (D / p) ≤
            lowerContinuousError (sieveParameter (D / p) Z) + finiteRosserError a n) := by
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by have := hodd p hpP; omega)
      have hp0 : (0 : ℝ) < p := by linarith
      have hpD : (p : ℝ) < D := by
        simpa only [pow_one, Nat.cast_one] using
          nat_pow_lt_of_lt_sieveParameter D p 1 (by linarith) hp1 (by simpa only [Nat.cast_one] using hsp)
      have hchildD : 1 < D / p := (one_lt_div hp0).mpr hpD
      have hchild : D / p ≤ a ^ n := by
        apply (div_le_iff₀ hp0).mpr
        calc
          D ≤ a ^ (n + 1) := hlevel
          _ = a ^ n * a := pow_succ _ _
          _ ≤ a ^ n * p := mul_le_mul_of_nonneg_left (ham p hpP).le (pow_nonneg (by linarith) n)
      exact ih hn' (D / p) hchildD hchild
    have herr (r : ℝ) (hr : r ≤ 10 ^ 18) :
        32768 / Real.log a + finiteRosserError a n * (2 * r) ≤
          finiteRosserError a (n + 1) := by
      apply le_trans _ (finiteRosserError_step a ha1 n)
      have hc : 32768 / Real.log a ≤ (1000000 : ℝ) / Real.log a :=
        div_le_div_of_nonneg_right (by norm_num) hla.le
      have hm : finiteRosserError a n * (2 * r) ≤ 16 * (10 ^ 18 : ℝ) * finiteRosserError a n := by
        nlinarith [mul_le_mul_of_nonneg_left hr he]
      exact add_le_add hc hm
    constructor
    · intro Z hZ hs
      obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Z ≠ 0)
      simp only [Nat.cast_succ] at hs ⊢
      have hZ1 : (1 : ℝ) < (z : ℝ) + 1 := by
        exact_mod_cast (show 1 < z + 1 by omega)
      by_cases haz : a ≤ (z : ℝ)
      · by_cases hs3 : sieveParameter D (z + 1) ≤ 3
        · have hmajor : ∀ p ∈ Ioc ⌊a⌋₊ (rosserCubeCutoff D), p ∈ P →
              rosserRelativeDefect P p false (D / p) ≤
                lowerContinuousError (sieveParameter D p - 1) + finiteRosserError a n := by
            intro p hp hpP
            have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by have := hodd p hpP; omega)
            have hp3 : (p : ℝ) ^ 3 < D := by
              have hpm : (p : ℝ) ≤ rosserCubeCutoff D := by exact_mod_cast (mem_Ioc.mp hp).2
              exact (show (p : ℝ) ^ 3 ≤ (rosserCubeCutoff D : ℝ) ^ 3 by gcongr).trans_lt
                (rosserCubeCutoff_cube_bounds D (by linarith)).1
            have hsp : 3 < sieveParameter D p := by
              simpa only [Nat.cast_ofNat] using lt_sieveParameter_of_nat_pow_lt D p 3 hp1 hp3
            have heq := sieveParameter_div_self D p (by linarith) hp1
            have hh := (hrec p hpP (by linarith)).2 p (by have := hodd p hpP; omega) (by rw [heq]; linarith)
            rwa [heq] at hh
          have hb := rosser_initial_upper_bound P hP hodd a ha hsupport hlog D (10 ^ 18)
            (finiteRosserError a n) hD (by positivity) he hLB z haz
            (by simpa only [Nat.cast_add, Nat.cast_one] using hs) hs3 hmajor
          have hbudget := finiteRosserError_step a ha1 n
          simpa only [Nat.cast_add, Nat.cast_one] using
            hb.trans (by linarith)
        · have hs3' : 3 < sieveParameter D ((z : ℝ) + 1) := by
            change ¬sieveParameter D (z + 1) ≤ 3 at hs3
            simpa only [Nat.cast_add, Nat.cast_one] using lt_of_not_ge hs3
          have hsz : 3 < sieveParameter D z :=
            hs3'.trans_le (sieveParameter_antitone hD (by change 1 < (z : ℝ); linarith)
              hZ1 (by push_cast; linarith))
          have hmajor : ∀ p ∈ Ioc ⌊a⌋₊ z, p ∈ P →
              rosserRelativeDefect P p false (D / p) ≤
                lowerContinuousError (sieveParameter D p - 1) + finiteRosserError a n := by
            intro p hp hpP
            have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by have := hodd p hpP; omega)
            have hsp := sieveParameter_antitone hD hp1
              (show (z : ℝ) ∈ Set.Ioi 1 by change 1 < (z : ℝ); linarith)
              (by exact_mod_cast (mem_Ioc.mp hp).2)
            have heq := sieveParameter_div_self D p (by linarith) hp1
            have hh := (hrec p hpP (by linarith)).2 p (by have := hodd p hpP; omega)
              (by rw [heq]; linarith)
            rwa [heq] at hh
          have hb := rosserRelativeDefect_smooth_upper_bound P hP hodd a ha ham z haz D
            (finiteRosserError a n) hD he hlog hsz hmajor
          have hcont := antitoneOn_upperContinuousError hs
            (show 1 < sieveParameter D z by linarith)
            (sieveParameter_antitone hD (by change 1 < (z : ℝ); linarith) hZ1 (by push_cast; linarith))
          have hr : Real.log (z : ℝ) / Real.log a ≤ (10 ^ 18 : ℝ) := by
            have hzD : (z : ℝ) < D := by
              have h := nat_pow_lt_of_lt_sieveParameter D z 1 (by linarith)
                (by linarith) (by norm_num only [Nat.cast_one]; linarith)
              simpa only [pow_one] using h
            exact (div_le_div_of_nonneg_right
              (Real.log_le_log (by linarith : (0 : ℝ) < z) hzD.le) hla.le).trans hLB
          have hbudget := herr (Real.log z / Real.log a) hr
          simpa only [Nat.cast_add, Nat.cast_one] using hb.trans (by linarith)
      · have hsmall : ((z + 1 : ℕ) : ℝ) ≤ 2 * a := by push_cast; linarith
        rw [rosserRelativeDefect_eq_zero_of_cutoff P hP hodd a hsupport (z + 1) hsmall true D (by simp)]
        exact add_nonneg (upperContinuousError_bounds _ hs).1 he'
    · intro Z hZ hs
      have hZ1 : (1 : ℝ) < Z := by exact_mod_cast (show 1 < Z by omega)
      by_cases hs2 : sieveParameter D Z = 2
      · have hstop := level_le_pow_of_sieveParameter_le D Z 2 (by linarith) hZ1 (by simpa using hs2.le)
        rw [rosserRelativeDefect_lower_stopped P hP hodd Z D hstop, hs2, lowerContinuousError_two]
        exact le_add_of_nonneg_right he'
      · have hs2' : 2 < sieveParameter D Z := lt_of_le_of_ne hs (Ne.symm hs2)
        have hactive : (Z : ℝ) ^ 2 < D :=
          nat_pow_lt_of_lt_sieveParameter D Z 2 (by linarith) hZ1 (by simpa using hs2')
        obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Z ≠ 0)
        simp only [Nat.cast_succ] at hs hs2' hactive hZ1 ⊢
        by_cases haz : a ≤ (z : ℝ)
        · have hsz : 2 < sieveParameter D z := hs2'.trans_le
            (sieveParameter_antitone hD (by change 1 < (z : ℝ); linarith) hZ1 (by push_cast; linarith))
          have hmajor : ∀ p ∈ Ioc ⌊a⌋₊ z, p ∈ P →
              rosserRelativeDefect P p true (D / p) ≤
                upperContinuousError (sieveParameter D p - 1) + finiteRosserError a n := by
            intro p hp hpP
            have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by have := hodd p hpP; omega)
            have hsp := sieveParameter_antitone hD hp1
              (show (z : ℝ) ∈ Set.Ioi 1 by change 1 < (z : ℝ); linarith)
              (by exact_mod_cast (mem_Ioc.mp hp).2)
            have heq := sieveParameter_div_self D p (by linarith) hp1
            have hh := (hrec p hpP (by linarith)).1 p (by have := hodd p hpP; omega)
              (by rw [heq]; linarith)
            rwa [heq] at hh
          have hb := rosserRelativeDefect_smooth_lower_bound P hP hodd a ha ham z haz D
            (finiteRosserError a n) hD he hlog hsz (by simpa only [Nat.cast_add, Nat.cast_one] using hactive) hmajor
          have hcont := antitoneOn_lowerContinuousError hs (show 2 ≤ sieveParameter D z by linarith)
            (sieveParameter_antitone hD (by change 1 < (z : ℝ); linarith) hZ1 (by push_cast; linarith))
          have hr : Real.log (z : ℝ) / Real.log a ≤ (10 ^ 18 : ℝ) := by
            have hzD : (z : ℝ) < D := by
              have h := nat_pow_lt_of_lt_sieveParameter D z 1 (by linarith)
                (by linarith) (by norm_num only [Nat.cast_one]; linarith)
              simpa only [pow_one] using h
            exact (div_le_div_of_nonneg_right
              (Real.log_le_log (by linarith : (0 : ℝ) < z) hzD.le) hla.le).trans hLB
          have hbudget := herr (Real.log z / Real.log a) hr
          simpa only [Nat.cast_add, Nat.cast_one] using hb.trans (by linarith)
        · have hsmall : ((z + 1 : ℕ) : ℝ) ≤ 2 * a := by push_cast; linarith
          rw [rosserRelativeDefect_eq_zero_of_cutoff P hP hodd a hsupport (z + 1) hsmall false D
            (by rintro ⟨_, hh⟩; push_cast at hh; linarith)]
          exact add_nonneg (lowerContinuousError_bounds _ hs).1 he'

end Erdos287.LinearSieve
