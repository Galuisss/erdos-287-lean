import Erdos287.DICutoff.Fourier
import Erdos287.DIPoisson.Block

namespace Erdos287.DITail

noncomputable section
open scoped SchwartzMap FourierTransform

/-- The complete-sum trivial bound removes the Poisson modulus denominator. -/
theorem cellFrequency_norm_le (r : ℕ) {D : ℝ} (hD : 0 ≤ D) (C : ℝ)
    (u v c : ℕ+) (n h : ℤ) :
    ‖DIPoisson.cellFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C u v c n h‖ ≤
      D * ‖(𝓕 (DICutoff.schwartzPhi r))
        ((D / (DIPoisson.cellModulus v c : ℝ)) * h)‖ := by
  have hq : (0 : ℝ) < DIPoisson.cellModulus v c := by exact_mod_cast NeZero.pos (DIPoisson.cellModulus v c)
  unfold DIPoisson.cellFrequency
  split_ifs with hcop
  · rw [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hD hq.le), norm_mul]
    have hc : ‖DICutoff.schwartzPhi r ((c : ℝ) / C)‖ ≤ 1 := by
      simp only [DICutoff.schwartzPhi_apply, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (DICutoff.phi_bounds r _).1]
      exact (DICutoff.phi_bounds r _).2
    calc
      _ ≤ 1 * ((D / (DIPoisson.cellModulus v c : ℝ)) *
          (‖(𝓕 (DICutoff.schwartzPhi r)) ((D / (DIPoisson.cellModulus v c : ℝ)) * h)‖ *
            (DIPoisson.cellModulus v c : ℝ))) := by
        apply mul_le_mul hc _ (by positivity) (by norm_num)
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hD hq.le)
        exact mul_le_mul_of_nonneg_left (DIPoisson.kloosterman_norm_le_modulus _ _) (norm_nonneg _)
      _ = _ := by field_simp
  · simp only [norm_zero]
    positivity

/-- A power tail can be compared with the square-reciprocal tail without a loss exponential in `j`. -/
theorem scaled_fourier_tail_bound (r j : ℕ) (hj : j ≤ r + 1) (hj2 : 2 ≤ j)
    {D q H Y : ℝ} (hD : 0 < D) (hq : 0 < q) (hH : 0 < H) (hY : 0 ≤ Y)
    (hqD : q / D ≤ H * Y) {t : ℝ} (ht : H < |t|) :
    ‖(𝓕 (DICutoff.schwartzPhi r)) ((D / q) * t)‖ ≤
      5 * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * H ^ 2 * (t ^ 2)⁻¹ := by
  have ht0 : t ≠ 0 := abs_pos.mp (hH.trans ht)
  have hta : 0 < |t| := abs_pos.mpr ht0
  have hs : (D / q) * t ≠ 0 := mul_ne_zero (div_ne_zero hD.ne' hq.ne') ht0
  have hf := DICutoff.schwartzPhi_fourier_decay r j hj hs
  have hab : |(D / q) * t| = (D / q) * |t| := by rw [abs_mul, abs_of_pos (div_pos hD hq)]
  have he : (16 * (r + 1 : ℝ)) / |(D / q) * t| =
      (16 * (r + 1 : ℝ)) * ((q / D) / |t|) := by
    rw [hab]
    field_simp
  rw [he, mul_pow] at hf
  have hratio : H / |t| ≤ 1 := (div_le_one hta).mpr ht.le
  have hpow : (H / |t|) ^ j ≤ (H / |t|) ^ 2 :=
    pow_le_pow_of_le_one (div_nonneg hH.le hta.le) hratio hj2
  calc
    _ ≤ 5 * ((16 * (r + 1 : ℝ)) ^ j * ((q / D) / |t|) ^ j) := hf
    _ ≤ 5 * ((16 * (r + 1 : ℝ)) ^ j * ((H * Y) / |t|) ^ j) := by
      gcongr
    _ = 5 * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * (H / |t|) ^ j := by
      rw [mul_div_assoc, mul_pow]
      ring
    _ ≤ 5 * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * (H / |t|) ^ 2 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [div_pow, sq_abs]; ring

theorem cellFrequency_tail_bound (r j : ℕ) (hj : j ≤ r + 1) (hj2 : 2 ≤ j)
    {D H Y : ℝ} (hD : 0 < D) (hH : 0 < H) (hY : 0 ≤ Y) (C : ℝ)
    (u v c : ℕ+) (n h : ℤ)
    (hqD : (DIPoisson.cellModulus v c : ℝ) / D ≤ H * Y) (hh : H < |(h : ℝ)|) :
    ‖DIPoisson.cellFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C u v c n h‖ ≤
      5 * D * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * H ^ 2 * ((h : ℝ) ^ 2)⁻¹ := by
  have hq : (0 : ℝ) < DIPoisson.cellModulus v c := by exact_mod_cast NeZero.pos (DIPoisson.cellModulus v c)
  calc
    _ ≤ D * ‖(𝓕 (DICutoff.schwartzPhi r)) ((D / (DIPoisson.cellModulus v c : ℝ)) * h)‖ :=
      cellFrequency_norm_le r hD.le C u v c n h
    _ ≤ D * (5 * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * H ^ 2 * ((h : ℝ) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left (scaled_fourier_tail_bound r j hj hj2 hD hq hH hY hqD hh) hD.le
    _ = _ := by ring

end

end Erdos287.DITail
