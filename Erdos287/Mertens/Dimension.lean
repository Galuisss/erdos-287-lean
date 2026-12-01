import Erdos287.Mertens.FiniteProducts

/-! An explicit dimension-one estimate for the density `g(p) = 1 / (p - 1)`. -/

namespace Erdos287.Mertens

noncomputable section

open Real

theorem sieveIntervalProduct_pos {u z : ℕ} (hu : 2 ≤ u) :
    0 < sieveIntervalProduct u z := by
  apply Finset.prod_pos
  intro p hp
  have hpu := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have hinv : (1 : ℝ) / ((p : ℝ) - 1) < 1 :=
    (div_lt_one (by linarith : (0 : ℝ) < (p : ℝ) - 1)).mpr (by linarith)
  linarith

theorem sieve_dimension_bound {u z : ℕ} (hu : 16 ≤ u) (huz : u ≤ z)
    (hulog : 160 ≤ log (u : ℝ)) :
    (sieveIntervalProduct u z)⁻¹ ≤
      (log (z : ℝ) / log (u : ℝ)) *
        (1 + 160 / log (u : ℝ) + 16 / (u : ℝ)) := by
  have hu2 : (2 : ℝ) ≤ u := by exact_mod_cast (show 2 ≤ u by omega)
  have hz2 : (2 : ℝ) ≤ z := by exact_mod_cast (show 2 ≤ z by omega)
  have hu0 : (0 : ℝ) < u := by linarith
  have hu1 : (1 : ℝ) < u := by linarith
  have hz1 : (1 : ℝ) < z := by linarith
  have hlu : 0 < log (u : ℝ) := log_pos hu1
  have hlz : 0 < log (z : ℝ) := log_pos hz1
  have hlogs : log (u : ℝ) ≤ log (z : ℝ) :=
    log_le_log hu0 (by exact_mod_cast huz)
  let ε : ℝ := 40 / log (u : ℝ)
  let δ : ℝ := 4 / (u : ℝ)
  have he0 : 0 ≤ ε := by positivity
  have hd0 : 0 ≤ δ := by positivity
  have he1 : ε ≤ 1 / 4 := by
    dsimp [ε]
    apply (div_le_iff₀ hlu).mpr
    linarith
  have hd1 : δ ≤ 1 / 4 := by
    dsimp [δ]
    apply (div_le_iff₀ hu0).mpr
    have hu16 : (16 : ℝ) ≤ u := by exact_mod_cast hu
    linarith
  have hem : ε + δ ≤ 1 / 2 := by linarith
  let a := exp eulerMascheroniConstant * log (u : ℝ) * primeProduct (u : ℝ)
  let b := exp eulerMascheroniConstant * log (z : ℝ) * primeProduct (z : ℝ)
  have ha : a ≤ 1 + ε := by
    have := (abs_le.mp (normalized_primeProduct_error hu2 (by linarith))).2
    change a - 1 ≤ ε at this
    linarith
  have hb : 1 - ε ≤ b := by
    have hm := (abs_le.mp (normalized_primeProduct_error hz2 (by linarith))).1
    have hez : 40 / log (z : ℝ) ≤ ε := by
      dsimp [ε]
      exact div_le_div_of_nonneg_left (by norm_num) hlu hlogs
    change -(40 / log (z : ℝ)) ≤ b - 1 at hm
    linarith
  obtain ⟨hc0, hc1, hc⟩ := intervalCorrection_bounds (z := z) (show 2 ≤ u by omega)
  have hcl : 1 - δ ≤ intervalCorrection u z := by change 1 - intervalCorrection u z ≤ δ at hc; linarith
  have hbc : 1 - (ε + δ) ≤ b * intervalCorrection u z := by
    have h := mul_le_mul hb hcl (by linarith : 0 ≤ 1 - δ) (by linarith : 0 ≤ b)
    nlinarith [mul_nonneg he0 hd0]
  have hscale : a ≤ (1 + 4 * (ε + δ)) * (b * intervalCorrection u z) := by
    have hm := mul_le_mul_of_nonneg_left hbc (by linarith : 0 ≤ 1 + 4 * (ε + δ))
    have he2 : 4 * (ε + δ) ^ 2 ≤ 2 * (ε + δ) := by
      nlinarith [sq_nonneg (ε + δ - 1 / 4)]
    nlinarith
  have hP := primeProduct_pos hu1
  have hfactor : 0 < exp eulerMascheroniConstant * primeProduct (u : ℝ) :=
    mul_pos (exp_pos _) hP
  have heq := twoStageProduct_eq (show 2 ≤ u by omega) huz
  have hmain : log (u : ℝ) ≤
      (1 + 4 * (ε + δ)) * log (z : ℝ) * sieveIntervalProduct u z := by
    apply (mul_le_mul_iff_right₀ hfactor).mp
    convert hscale using 1
    · dsimp [a]; ring
    · dsimp [b]
      rw [mul_assoc (exp eulerMascheroniConstant * log (z : ℝ)), ← heq]
      ring
  have hSI := sieveIntervalProduct_pos (z := z) (show 2 ≤ u by omega)
  rw [inv_eq_one_div]
  apply (div_le_iff₀ hSI).mpr
  apply (mul_le_mul_iff_right₀ hlu).mp
  have hclear : (log (z : ℝ) / log (u : ℝ) *
      (1 + 160 / log (u : ℝ) + 16 / (u : ℝ)) * sieveIntervalProduct u z) * log (u : ℝ) =
      (1 + 4 * (ε + δ)) * log (z : ℝ) * sieveIntervalProduct u z := by
    dsimp [ε, δ]
    field_simp
    <;> ring
  nlinarith only [hmain, hclear]

end

end Erdos287.Mertens
