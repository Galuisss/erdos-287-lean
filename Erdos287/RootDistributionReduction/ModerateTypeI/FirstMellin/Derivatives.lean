import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.Profile

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory Finset
open scoped SchwartzMap FourierTransform ContDiff

theorem real_iteratedDeriv_product_bound {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (u : ℝ)
    (hfn : ∀ i ≤ 10, ‖iteratedDeriv i f u‖ ≤ C) (hgn : ∀ i ≤ 10, ‖iteratedDeriv i g u‖ ≤ D)
    {j : ℕ} (hj : j ≤ 10) : ‖iteratedDeriv j (fun x ↦ f x * g x) u‖ ≤ 1024 * C * D := by
  change ‖iteratedDeriv j (f * g) u‖ ≤ _
  rw [iteratedDeriv_mul (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ range (j + 1), (j.choose i : ℝ) * C * D := by
      apply sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
      simp only [norm_mul, Complex.norm_natCast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hfn i (hij.trans hj)) (Nat.cast_nonneg _))
        (hgn (j - i) (by omega)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hC)
    _ = (2 : ℝ) ^ j * C * D := by
      rw [← sum_mul, ← sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hj) hC) hD

attribute [local irreducible] DICutoff.order

theorem typeIFirstMellinWindow_derivative_fixed {j : ℕ} (hj : j ≤ 10) (u : ℝ) :
    ‖iteratedDeriv j (fun x : ℝ ↦ DICutoff.schwartzPhi DICutoff.order (x / 2 + 2)) u‖ ≤ fixedSourceConstant := by
  let P : ℝ → ℂ := fun x ↦ DICutoff.schwartzPhi DICutoff.order (x + 2)
  have hP : ContDiff ℝ j P := (((DICutoff.schwartzPhi DICutoff.order).smooth ⊤).comp
    (contDiff_id.add contDiff_const)).of_le (by simp)
  have he : (fun x : ℝ ↦ DICutoff.schwartzPhi DICutoff.order (x / 2 + 2)) =
      fun x ↦ P ((1 / 2 : ℝ) * x) := by
    funext x
    dsimp [P]
    congr 1
    ring
  rw [he, iteratedDeriv_comp_const_smul hP (1 / 2 : ℝ)]
  simp only [P, iteratedDeriv_comp_add_const, norm_smul, Real.norm_eq_abs, abs_pow,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hd := DICutoff.schwartzPhi_derivative_bound DICutoff.order j
    (hj.trans (by norm_num [DICutoff.order])) ((1 / 2 : ℝ) * u + 2)
  calc
    _ ≤ (1 / 2 : ℝ) ^ j * (16 * (DICutoff.order + 1 : ℝ)) ^ j :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ (16 * (DICutoff.order + 1 : ℝ)) ^ j :=
      mul_le_of_le_one_left (by positivity) (show (1 / 2 : ℝ) ^ j ≤ 1 from
        pow_le_one₀ (by norm_num) (by norm_num))
    _ ≤ (16 * (DICutoff.order + 1 : ℝ)) ^ (10 : ℕ) :=
      pow_le_pow_right₀ (by norm_num [DICutoff.order]) hj
    _ ≤ fixedSourceConstant := by norm_num [DICutoff.order, fixedSourceConstant]

attribute [local irreducible] fixedSourceConstant

theorem typeIFirstFourierProfile_derivative_zero (r j : ℕ) (τ a : ℝ) {u : ℝ} (hu : u ∉ Icc (-3 : ℝ) 6) :
    iteratedDeriv j (typeIFirstFourierProfile r τ a) u = 0 := by
  have ht : tsupport (typeIFirstFourierProfile r τ a) ⊆ Icc (-3 : ℝ) 6 :=
    closure_minimal (typeIFirstFourierProfile_support r τ a) isClosed_Icc
  have hn : u ∉ tsupport (typeIFirstFourierProfile r τ a) := fun hh ↦ hu (ht hh)
  have hz : iteratedFDeriv ℝ j (typeIFirstFourierProfile r τ a) u = 0 :=
    Function.notMem_support.mp (fun h ↦ hn (support_iteratedFDeriv_subset j h))
  rw [iteratedDeriv_eq_iteratedFDeriv, hz]
  rfl

theorem typeIFirstFourierProfile_derivative_fixed (τ a u : ℝ) {j : ℕ} (hj : j ≤ 10) :
    ‖iteratedDeriv j (typeIFirstFourierProfile DICutoff.order τ a) u‖ ≤
      fixedSourceConstant ^ 5 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2 := by
  have hC0 : 0 ≤ fixedSourceConstant := zero_le_one.trans fixedSourceConstant_one_le
  by_cases hu : u ∈ Icc (-3 : ℝ) 6
  · have hw : ContDiff ℝ ∞ (fun x : ℝ ↦ DICutoff.schwartzPhi DICutoff.order (x / 2 + 2)) :=
      ((DICutoff.schwartzPhi DICutoff.order).smooth ⊤).comp ((contDiff_id.div_const 2).add contDiff_const)
    have hf : ContDiff ℝ ∞ (fun x : ℝ ↦ 𝓕 (twistedSchwartzPhi DICutoff.order τ) (a * Real.exp x)) :=
      ((𝓕 (twistedSchwartzPhi DICutoff.order τ)).smooth ⊤).comp (contDiff_const.mul Real.contDiff_exp)
    apply (real_iteratedDeriv_product_bound hw hf hC0 (by positivity) u
      (fun i hi ↦ typeIFirstMellinWindow_derivative_fixed hi u)
      (fun i hi ↦ twistedPhiFourier_log_scale_fixed τ hi (by linarith only [hu.1])) hj).trans
    have h1024 : (1024 : ℝ) ≤ fixedSourceConstant := by norm_num [fixedSourceConstant]
    calc
      _ = 1024 * (fixedSourceConstant *
          (fixedSourceConstant ^ 3 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2)) := by ring
      _ ≤ fixedSourceConstant * (fixedSourceConstant *
          (fixedSourceConstant ^ 3 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2)) :=
        mul_le_mul_of_nonneg_right h1024 (by positivity)
      _ = _ := by ring
  · rw [typeIFirstFourierProfile_derivative_zero DICutoff.order j τ a hu, norm_zero]
    positivity

end

end Erdos287.PairPrimeMoment
