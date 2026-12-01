import Erdos287.RootDistributionReduction.DoubleRootCompletion

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local instance] lcmNeZero

theorem finite_root_frequency_abs_le {N M : ℝ} (hN : 0 < N) (q₁ q₂ : ℕ)
    {h : ℤ} (hh : h ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊) :
    |(h : ℝ)| ≤ doubleRootHeight N M q₁ q₂ := by
  have hH : 0 ≤ doubleRootHeight N M q₁ q₂ := by
    unfold doubleRootHeight DITail.height
    positivity
  have hmem := mem_Icc.mp hh
  have hi : |h| ≤ (⌊doubleRootHeight N M q₁ q₂⌋₊ : ℤ) := abs_le.mpr hmem
  exact (show |(h : ℝ)| ≤ (⌊doubleRootHeight N M q₁ q₂⌋₊ : ℝ) by exact_mod_cast hi).trans (Nat.floor_le hH)

theorem doubleRootHeight_div_lcm_le {N M : ℝ} (hN : 0 < N) (hM : 0 < M)
    (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] :
    doubleRootHeight N M q₁ q₂ / (Nat.lcm q₁ q₂ : ℝ) ≤
      10 * N ^ DITail.omega * (M⁻¹ + (Nat.lcm q₁ q₂ : ℝ)⁻¹) := by
  have hL : (0 : ℝ) < Nat.lcm q₁ q₂ := by exact_mod_cast NeZero.pos (Nat.lcm q₁ q₂)
  unfold doubleRootHeight DITail.height
  simp only [one_mul]
  have hmax : max 1 ((Nat.lcm q₁ q₂ : ℝ) / M) ≤ 1 + (Nat.lcm q₁ q₂ : ℝ) / M :=
    max_le (le_add_of_nonneg_right (by positivity)) (by linarith)
  have hh := mul_le_mul_of_nonneg_left hmax (show 0 ≤ 10 * N ^ DITail.omega by positivity)
  apply (div_le_div_of_nonneg_right hh hL.le).trans_eq
  field_simp
  ring

theorem trace_argument_small_of_height {M L H : ℝ} (hL : 0 < L) {h b : ℤ}
    (hh : |(h : ℝ)| ≤ H) (hb : 0 ≤ b) (hbL : (b : ℝ) ≤ L) (hHL : H / L ≤ 1 / (10000 : ℝ) ^ 2) :
    4 * Real.pi * Real.sqrt |((h : ℝ) * (b : ℝ))| / L ≤ 1 / 100 := by
  have hbR : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have hH : 0 ≤ H := (abs_nonneg _).trans hh
  have hab : |((h : ℝ) * (b : ℝ))| ≤ H * L := by
    rw [abs_mul, abs_of_nonneg hbR]
    exact mul_le_mul hh hbL hbR hH
  have hheight : H * L ≤ (L / 10000) ^ 2 := by
    have hh' := (div_le_iff₀ hL).mp hHL
    have hm := mul_le_mul_of_nonneg_right hh' hL.le
    nlinarith only [hm]
  have hsqrt : Real.sqrt |((h : ℝ) * (b : ℝ))| ≤ L / 10000 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hab.trans hheight⟩
  apply (div_le_iff₀ hL).mpr
  have hm := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 4 * Real.pi by positivity)
  have hp := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (show 0 ≤ L / 10000 by positivity)
  nlinarith only [hm, hp, hL]

attribute [local irreducible] sieveDimension M26

theorem doubleRootHeight_trace_budget_M26 {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hM : N ^ (1 / 10 : ℝ) ≤ M) (hL : N ^ (1 / 10 : ℝ) ≤ (Nat.lcm q₁ q₂ : ℝ)) :
    doubleRootHeight N M q₁ q₂ / (Nat.lcm q₁ q₂ : ℝ) ≤ 1 / (10000 : ℝ) ^ 2 := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hM0 : 0 < M := (Real.rpow_pos_of_pos hN0 _).trans_le hM
  have hL0 : (0 : ℝ) < Nat.lcm q₁ q₂ := by exact_mod_cast NeZero.pos (Nat.lcm q₁ q₂)
  have hMInv : M⁻¹ ≤ (N ^ (1 / 10 : ℝ))⁻¹ := (inv_le_inv₀ hM0 (by positivity)).mpr hM
  have hLInv : (Nat.lcm q₁ q₂ : ℝ)⁻¹ ≤ (N ^ (1 / 10 : ℝ))⁻¹ := (inv_le_inv₀ hL0 (by positivity)).mpr hL
  have hlog := log_scale_lower_M26 hN
  have hpower : (10 : ℝ) ^ 12 ≤ N ^ (1 / 100 : ℝ) := by
    have he := Real.add_one_le_exp (Real.log N * (1 / 100 : ℝ))
    rw [← Real.rpow_def_of_pos hN0] at he
    linarith only [he, hlog]
  have hlarge : (10 : ℝ) ^ 12 ≤ N ^ (1 / 10 - DITail.omega) := hpower.trans
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [DITail.omega]))
  calc
    _ ≤ 10 * N ^ DITail.omega * (M⁻¹ + (Nat.lcm q₁ q₂ : ℝ)⁻¹) := doubleRootHeight_div_lcm_le hN0 hM0 q₁ q₂
    _ ≤ 10 * N ^ DITail.omega * ((N ^ (1 / 10 : ℝ))⁻¹ + (N ^ (1 / 10 : ℝ))⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add hMInv hLInv) (by positivity)
    _ = 20 / N ^ (1 / 10 - DITail.omega) := by
      rw [Real.rpow_sub hN0]
      field_simp
      ring
    _ ≤ 20 / (10 : ℝ) ^ 12 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hlarge
    _ ≤ _ := by norm_num

/-- Actual truncated h and the actual reduced second frequency satisfy the
small-argument hypothesis of the source LogTest trace. -/
theorem completed_trace_argument_small_M26 {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hM : N ^ (1 / 10 : ℝ) ≤ M) (hL : N ^ (1 / 10 : ℝ) ≤ (Nat.lcm q₁ q₂ : ℝ))
    {h : ℤ} (hh : h ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊)
    (m₁ : ZMod q₁) (m₂ : ZMod q₂) :
    4 * Real.pi * Real.sqrt |((h : ℝ) * (completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂ : ℝ))| /
      (Nat.lcm q₁ q₂ : ℝ) ≤ 1 / 100 :=
  trace_argument_small_of_height (M := M) (by exact_mod_cast NeZero.pos (Nat.lcm q₁ q₂))
    (finite_root_frequency_abs_le (pos_of_M26_quarter_le hN) q₁ q₂ hh)
    (completedRootPairReducedFrequency_nonneg _ _ _ _ _ _)
    (by exact_mod_cast (completedRootPairReducedFrequency_lt q₁ q₂ c₁ c₂ m₁ m₂).le)
    (doubleRootHeight_trace_budget_M26 hN q₁ q₂ hM hL)

end

end Erdos287.PairPrimeMoment
