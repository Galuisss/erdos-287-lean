import Erdos287.KernelIntegrals.Marginals

namespace Erdos287.KernelIntegrals

noncomputable section

lemma pow_mul_one_sub_le_one {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (1 + x) ^ n * (1 - n * x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    calc
      (1 + x) ^ n * (1 + x) * (1 - (n + 1) * x) ≤
          (1 + x) ^ n * (1 - n * x) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ n + 1 by positivity) (sq_nonneg x)]
      _ ≤ 1 := ih

lemma pow_le_one_add_twice {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hnx : n * x ≤ 1 / 2) :
    (1 + x) ^ n ≤ 1 + 2 * n * x := by
  have hn0 : 0 ≤ (n : ℝ) * x := by positivity
  have hp : 0 < 1 - n * x := by linarith
  apply (mul_le_mul_iff_left₀ hp).mp
  have h := pow_mul_one_sub_le_one hx n
  nlinarith [mul_nonneg hn0 (show 0 ≤ 1 - 2 * n * x by linarith)]

theorem mass_succ_ratio {k : ℝ} (hk : 1 < k) :
    mass (k + 1) / mass k = 1 + 1 / (k ^ 2 - 1) := by
  have hk0 : k ≠ 0 := by linarith
  have hkp : k + 1 ≠ 0 := by linarith
  have hden : k ^ 2 - 1 ≠ 0 := by nlinarith
  unfold mass
  field_simp [hk0, hkp, hden]
  ring

theorem mass_power_correction {k : ℝ} {n : ℕ} (hk : 4 ≤ k) (hn : (n : ℝ) ≤ k) :
    mass (k + 1) ^ n ≤ (1 + 4 / k) * mass k ^ n := by
  have hk0 : 0 < k := by linarith
  have hm := mass_pos (show 1 < k by linarith)
  have hden : 0 < k ^ 2 - 1 := by nlinarith
  have hx : 1 / (k ^ 2 - 1) ≤ 2 / k ^ 2 := by
    apply (div_le_div_iff₀ hden (sq_pos_of_pos hk0)).mpr
    nlinarith
  have hnx : (n : ℝ) * (2 / k ^ 2) ≤ 1 / 2 := by
    calc
      _ ≤ k * (2 / k ^ 2) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = 2 / k := by field_simp
      _ ≤ 1 / 2 := by apply (div_le_iff₀ hk0).mpr; linarith
  have hp : (mass (k + 1) / mass k) ^ n ≤ 1 + 4 / k := by
    rw [mass_succ_ratio (by linarith)]
    calc
      _ ≤ (1 + 2 / k ^ 2) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ 1 + 2 * n * (2 / k ^ 2) := pow_le_one_add_twice (by positivity) hnx
      _ ≤ 1 + 4 / k := by
        have hmul := mul_le_mul_of_nonneg_right hn (show 0 ≤ 4 / k ^ 2 by positivity)
        have heq : k * (4 / k ^ 2) = 4 / k := by field_simp
        rw [heq] at hmul
        have hgoal : 2 * (n : ℝ) * (2 / k ^ 2) ≤ 4 / k := by
          convert hmul using 1
          ring
        linarith
  rw [div_pow, div_le_iff₀ (pow_pos hm _)] at hp
  exact hp

theorem log_succ_ratio_le {k : ℝ} (hk : 4 ≤ k) (hlog : 10 ≤ Real.log k) :
    Real.log (k + 1) / Real.log k ≤ 1 + 1 / (10 * k) := by
  have hk0 : 0 < k := by linarith
  have hl0 : 0 < Real.log k := by linarith
  have ha : Real.log (k + 1) - Real.log k ≤ 1 / k := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (k + 1) / k by positivity)
    rw [Real.log_div (by linarith) (ne_of_gt hk0)] at h
    convert h using 1
    field_simp
    ring
  apply (div_le_iff₀ hl0).mpr
  have hquot : 1 / k ≤ Real.log k / (10 * k) := by
    apply (div_le_div_iff₀ hk0 (by positivity : 0 < 10 * k)).mpr
    nlinarith
  simp only [div_eq_mul_inv, one_mul] at ha hquot ⊢
  nlinarith

theorem log_power_correction {k : ℝ} {m : ℕ} (hk : 4 ≤ k)
    (hlog : 10 ≤ Real.log k) (hm : m ≤ 2) :
    Real.log (k + 1) ^ (2 * m) ≤ (1 + 1 / k) * Real.log k ^ (2 * m) := by
  have hk0 : 0 < k := by linarith
  have hl0 : 0 < Real.log k := by linarith
  have hmR : ((2 * m : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show 2 * m ≤ 4 by omega)
  have hn : ((2 * m : ℕ) : ℝ) * (1 / (10 * k)) ≤ 1 / 2 := by
    apply (mul_le_mul_of_nonneg_right hmR (by positivity : 0 ≤ 1 / (10 * k))).trans
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 10 * k)).mpr
    linarith
  have hp : (Real.log (k + 1) / Real.log k) ^ (2 * m) ≤ 1 + 1 / k := by
    calc
      _ ≤ (1 + 1 / (10 * k)) ^ (2 * m) :=
        pow_le_pow_left₀ (by positivity [Real.log_pos (show 1 < k + 1 by linarith)])
          (log_succ_ratio_le hk hlog) _
      _ ≤ 1 + 2 * (2 * m : ℕ) * (1 / (10 * k)) := pow_le_one_add_twice (by positivity) hn
      _ ≤ 1 + 1 / k := by
        have h := mul_le_mul_of_nonneg_right hmR (show 0 ≤ 2 / (10 * k) by positivity)
        have heq : (4 : ℝ) * (2 / (10 * k)) ≤ 1 / k := by
          field_simp
          nlinarith
        have hgoal : 2 * ((2 * m : ℕ) : ℝ) * (1 / (10 * k)) ≤ 1 / k := by
          convert h.trans heq using 1
          ring
        linarith
  rw [div_pow, div_le_iff₀ (pow_pos hl0 _)] at hp
  exact hp

theorem rectangular_moment_correction {k : ℝ} {m n : ℕ} (hk : 4 ≤ k)
    (hlog : 10 ≤ Real.log k) (hm : m ≤ 2) (hn : (n : ℝ) ≤ k) :
    Real.log (k + 1) ^ (2 * m) * mass (k + 1) ^ n ≤
      (1 + 10 / k) * (Real.log k ^ (2 * m) * mass k ^ n) := by
  have hk0 : 0 < k := by linarith
  have hmass := mass_pos (show 1 < k by linarith)
  have hpoly : (1 + 1 / k) * (1 + 4 / k) ≤ 1 + 10 / k := by
    field_simp
    nlinarith
  calc
    _ ≤ ((1 + 1 / k) * Real.log k ^ (2 * m)) * ((1 + 4 / k) * mass k ^ n) :=
      mul_le_mul (log_power_correction hk hlog hm) (mass_power_correction hk hn)
        (by positivity [mass_pos (show 1 < k + 1 by linarith)]) (by positivity)
    _ = ((1 + 1 / k) * (1 + 4 / k)) * (Real.log k ^ (2 * m) * mass k ^ n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpoly (by positivity)

theorem smoothing_margin_le {k δ : ℝ} {m n : ℕ} (hk : 1 < k) (hδ : 0 < δ)
    (hlog : 72 ≤ Real.log k) (hm : m ≤ 2) (hmn : (m : ℝ) + n ≤ k) :
    kernelScale k δ * m * (k - 1) + 2 * kernelScale k δ * (m + n) ≤ δ / 20 := by
  have hh := kernelScale_pos hk hδ
  have hk0 : 0 < k := by linarith
  have hl0 : 0 < Real.log k := by linarith
  have hmR : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  have hfirst : kernelScale k δ * m * (k - 1) ≤ 2 * kernelScale k δ * k := by
    calc
      _ ≤ (kernelScale k δ * 2) * k :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmR hh.le) (by linarith)
          (by positivity) (by positivity)
      _ = _ := by ring
  have hsecond : 2 * kernelScale k δ * ((m : ℝ) + n) ≤ 2 * kernelScale k δ * k :=
    mul_le_mul_of_nonneg_left hmn (by positivity)
  calc
    _ ≤ 4 * kernelScale k δ * k := by linarith
    _ = 18 * δ / (5 * Real.log k) := by
      unfold kernelScale
      field_simp
      ring
    _ ≤ δ / 20 := by
      apply (div_le_iff₀ (by positivity : 0 < 5 * Real.log k)).mpr
      nlinarith [mul_nonneg hδ.le (show 0 ≤ Real.log k - 72 by linarith)]

theorem sieve_smoothing_margin {m n : ℕ} (hm : m ≤ 2) (hmn : m + n ≤ sieveDimension) :
    sieveKernelH * m * ((sieveDimension : ℝ) - 1) +
      2 * sieveKernelH * (m + n) ≤ sieveDelta / 20 := by
  apply smoothing_margin_le
  · have := sieveDimension_ge_26
    exact_mod_cast (by omega : 1 < sieveDimension)
  · norm_num [sieveDelta]
  · change 72 ≤ sieveLambda
    linarith [sieveLambda_gt]
  · exact hm
  · exact_mod_cast hmn

end

end Erdos287.KernelIntegrals
