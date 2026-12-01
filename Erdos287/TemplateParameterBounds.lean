import Erdos287.TemplateSelection
import Erdos287.TemplateBounds
import Erdos287.TemplateConstruction
import Erdos287.KernelParameters

/-! Explicit dyadic bounds for the factorial and sampling parameters of the template. -/

namespace Erdos287

private theorem sqrt_and_log_bounds (k : ℕ) (hk : 1000000 ≤ k) :
    1000 ≤ Real.sqrt k ∧ Real.log k ≤ 2 * Real.sqrt k := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk' : (1000000 : ℝ) ≤ k := by exact_mod_cast hk
  have hs := Real.sq_sqrt hk0
  have hs0 := Real.sqrt_nonneg (k : ℝ)
  constructor
  · nlinarith
  · have h := Real.log_le_rpow_div hk0 (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith

theorem template_factorial_log_le (k : ℕ) (hk : 1000000 ≤ k) :
    Real.log ((templateSelectionCutoff k).factorial : ℝ) ≤
      (k : ℝ) ^ 5 * Real.log 2 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨hs, hlog⟩ := sqrt_and_log_bounds k hk
  have hlog2lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2hi : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hpoly : (4 : ℝ) + 8 * Real.sqrt k ≤ (k : ℝ) / 32 := by
    nlinarith [Real.sq_sqrt hkpos.le]
  have hcut : Real.log (templateSelectionCutoff k : ℝ) ≤
      (k : ℝ) / 16 * Real.log 2 := by
    simp only [templateSelectionCutoff, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (pow_ne_zero _ hkpos.ne'),
      Real.log_pow, hlog16]
    have hm := mul_le_mul_of_nonneg_left hlog2lo (div_nonneg hkpos.le (by norm_num : (0 : ℝ) ≤ 16))
    nlinarith only [hlog, hlog2hi, hpoly, hm]
  have hfac := Real.log_le_log
    (show (0 : ℝ) < ((templateSelectionCutoff k).factorial : ℝ) by
      exact_mod_cast Nat.factorial_pos _)
    (show ((templateSelectionCutoff k).factorial : ℝ) ≤
        (templateSelectionCutoff k : ℝ) ^ templateSelectionCutoff k by
      exact_mod_cast Nat.factorial_le_pow (templateSelectionCutoff k))
  rw [Real.log_pow] at hfac
  calc
    Real.log ((templateSelectionCutoff k).factorial : ℝ) ≤
        (templateSelectionCutoff k : ℝ) * Real.log (templateSelectionCutoff k) := hfac
    _ ≤ (templateSelectionCutoff k : ℝ) * ((k : ℝ) / 16 * Real.log 2) :=
      mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg _)
    _ = (k : ℝ) ^ 5 * Real.log 2 := by
      simp only [templateSelectionCutoff, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring

/-- The diameter parameter used with the 26-group integer positions. -/
def sourceTemplateDiameter (k : ℕ) : ℕ :=
  templateSelectionDiameter k ((templateSelectionCutoff k).factorial ^ (k + 1))
    (146 * (1000000 * k))

theorem sourceTemplateDiameter_pos (k : ℕ) (hk : 0 < k) : 0 < sourceTemplateDiameter k := by
  dsimp [sourceTemplateDiameter, templateSelectionDiameter, templateSelectionScale]
  positivity

theorem sourceTemplateDiameter_le_two_pow (k : ℕ) (hk : 1000000 ≤ k) :
    sourceTemplateDiameter k ≤ 2 ^ (6 * k ^ 6) := by
  have hk0 : 0 < k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
  let R := (templateSelectionCutoff k).factorial
  let V := 146 * (1000000 * k)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast Nat.factorial_pos _
  have hVpos : (0 : ℝ) < (V + 1 : ℕ) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogk : Real.log k ≤ (k : ℝ) * Real.log 2 := by
    have h := Real.log_le_log hkpos
      (show (k : ℝ) ≤ (2 : ℝ) ^ k by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self)
    simpa only [Real.log_pow] using h
  have hlogV : Real.log (V + 1 : ℕ) ≤ (28 + (k : ℝ)) * Real.log 2 := by
    have hV : V + 1 ≤ 268435456 * k := by dsimp [V]; omega
    have hV' : ((V + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 28 * k := by
      norm_num only [show (2 : ℝ) ^ 28 = 268435456 by norm_num]
      exact_mod_cast hV
    have h := Real.log_le_log hVpos hV'
    rw [Real.log_mul (by positivity : (2 : ℝ) ^ 28 ≠ 0) hkpos.ne', Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    nlinarith only [h, hlogk]
  have hlogconst : Real.log (10000000 : ℝ) ≤ 24 * Real.log 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 10000000)
      (by norm_num : (10000000 : ℝ) ≤ 2 ^ 24)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hlogR : Real.log (R : ℝ) ≤ (k : ℝ) ^ 5 * Real.log 2 :=
    template_factorial_log_le k hk
  have hU : Real.log (sourceTemplateDiameter k : ℝ) =
      Real.log (10000000 : ℝ) + 4 * Real.log k +
        2 * ((k + 1 : ℝ) * Real.log R) + 2 * Real.log (V + 1 : ℕ) := by
    simp only [sourceTemplateDiameter, templateSelectionDiameter, templateSelectionScale,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    dsimp [R, V] at hRpos hVpos ⊢
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hVpos
    rw [Real.log_mul (by positivity) hVpos.ne',
      Real.log_mul (by positivity) hVpos.ne',
      Real.log_mul (by positivity) (pow_ne_zero _ (pow_pos hRpos _).ne'),
      Real.log_mul (by norm_num : (10000000 : ℝ) ≠ 0) (pow_ne_zero _ hkpos.ne'),
      Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    push_cast
    ring
  have hpoly : (80 : ℝ) + 6 * k ≤ 2 * (k : ℝ) ^ 6 := by
    have hk' : (1000000 : ℝ) ≤ k := by exact_mod_cast hk
    have hp : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 6 :=
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ k) (by decide : 2 ≤ 6)
    nlinarith
  have hpow : (k + 1 : ℝ) * (k : ℝ) ^ 5 ≤ 2 * (k : ℝ) ^ 6 := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith [mul_nonneg (pow_nonneg hkpos.le 5) (sub_nonneg.mpr hk')]
  have hUbound : Real.log (sourceTemplateDiameter k : ℝ) ≤
      (6 * (k : ℝ) ^ 6) * Real.log 2 := by
    rw [hU]
    have hRscaled := mul_le_mul_of_nonneg_left hlogR (by positivity : 0 ≤ 2 * (k + 1 : ℝ))
    have hpoly' := mul_le_mul_of_nonneg_right hpoly hlog2.le
    have hpow' := mul_le_mul_of_nonneg_right hpow hlog2.le
    nlinarith only [hlogconst, hlogk, hlogV, hRscaled, hpoly', hpow']
  have h := (Real.log_le_log_iff
    (show (0 : ℝ) < sourceTemplateDiameter k by exact_mod_cast sourceTemplateDiameter_pos k hk0)
    (show (0 : ℝ) < (2 : ℝ) ^ (6 * k ^ 6) by positivity)).mp
      (show Real.log (sourceTemplateDiameter k : ℝ) ≤ Real.log ((2 : ℝ) ^ (6 * k ^ 6)) by
        rw [Real.log_pow]
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hUbound)
  exact_mod_cast h

theorem sieveDimension_ge_million : 1000000 ≤ sieveDimension := by
  have hkpos : (0 : ℝ) < sieveDimension := by exact_mod_cast sieveDimension_pos
  have hlog := Real.log_le_sub_one_of_pos hkpos
  have h := sieveLambda_gt
  unfold sieveLambda at h
  exact_mod_cast (show (1000000 : ℝ) ≤ sieveDimension by linarith)

theorem sourceTemplateDiameter_sieveDimension_le :
    sourceTemplateDiameter sieveDimension ≤ 2 ^ (6 * sieveDimension ^ 6) :=
  sourceTemplateDiameter_le_two_pow sieveDimension sieveDimension_ge_million

theorem groupTemplateDiameter_le_two_pow {L : ℕ} (hk : 1000000 ≤ 26 * L) :
    groupTemplateDiameter L ≤ 2 ^ (6 * (26 * L) ^ 6) := by
  change sourceTemplateDiameter (26 * L) ≤ _
  exact sourceTemplateDiameter_le_two_pow _ hk

namespace GroupedTemplateConstruction

variable {L : ℕ} (G : GroupedTemplateConstruction L)

theorem height_le_dyadic (hk : 1000000 ≤ 26 * L) :
    G.template.height ≤ 2 ^ (3 * (26 * L) ^ 8 + 1) := by
  exact G.template.height_le_dyadic_of_translation (by omega) G.selected
    G.selected_increasing
    (Nat.succ_le_of_lt (sourceTemplateDiameter_pos _ (by omega)))
    G.selected_bound G.point_eq G.translate_bound (groupTemplateDiameter_le_two_pow hk)

theorem modulus_le_dyadic (hk : 1000000 ≤ 26 * L) :
    G.template.modulus ≤ 2 ^ ((26 * L) ^ 10) :=
  G.template.modulus_le_dyadic_of_height (by omega) (G.height_le_dyadic hk)

theorem height_le_at_sieveDimension (hdim : 26 * L = sieveDimension) :
    G.template.height ≤ 2 ^ (3 * sieveDimension ^ 8 + 1) := by
  have hk : 1000000 ≤ 26 * L := by rw [hdim]; exact sieveDimension_ge_million
  calc
    G.template.height ≤ 2 ^ (3 * (26 * L) ^ 8 + 1) := G.height_le_dyadic hk
    _ = _ := by rw [hdim]

end GroupedTemplateConstruction

end Erdos287
