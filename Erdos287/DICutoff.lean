import Erdos287.KernelIntegrals.UniformAverage
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

namespace Erdos287.DICutoff

noncomputable section

open Set MeasureTheory
open scoped ContDiff BigOperators

/-- The separable DI majorant in one coordinate. -/
def phi (r : ℕ) (t : ℝ) : ℝ :=
  KernelIntegrals.averagedCutoff r (2 - 2 * t) *
    KernelIntegrals.averagedCutoff r (t - 4)

theorem phi_bounds (r : ℕ) (t : ℝ) : 0 ≤ phi r t ∧ phi r t ≤ 1 := by
  have ha := KernelIntegrals.averagedCutoff_bounds r (2 - 2 * t)
  have hb := KernelIntegrals.averagedCutoff_bounds r (t - 4)
  exact ⟨mul_nonneg ha.1 hb.1, (mul_le_mul ha.2 hb.2 hb.1 (by norm_num)).trans_eq (by ring)⟩

theorem phi_contDiff (r : ℕ) : ContDiff ℝ ∞ (phi r) := by
  exact ((KernelIntegrals.averagedCutoff_contDiff r).comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
    ((KernelIntegrals.averagedCutoff_contDiff r).comp (contDiff_id.sub contDiff_const))

theorem phi_eq_one {r : ℕ} {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 4) : phi r t = 1 := by
  rw [phi, KernelIntegrals.averagedCutoff_eq_one (by linarith [ht.1]),
    KernelIntegrals.averagedCutoff_eq_one (by linarith [ht.2]), one_mul]

theorem phi_eq_zero_left {r : ℕ} {t : ℝ} (ht : t ≤ 1 / 2) : phi r t = 0 := by
  rw [phi, KernelIntegrals.averagedCutoff_eq_zero (by linarith), zero_mul]

theorem phi_eq_zero_right {r : ℕ} {t : ℝ} (ht : 5 ≤ t) : phi r t = 0 := by
  rw [phi, KernelIntegrals.averagedCutoff_eq_zero (r := r) (x := t - 4) (by linarith), mul_zero]

theorem support_phi_subset (r : ℕ) : Function.support (phi r) ⊆ Icc (1 / 2 : ℝ) 5 := by
  intro t ht
  constructor
  · by_contra h
    exact ht (phi_eq_zero_left (le_of_lt (lt_of_not_ge h)))
  · by_contra h
    exact ht (phi_eq_zero_right (le_of_lt (lt_of_not_ge h)))

theorem tsupport_phi_subset (r : ℕ) : tsupport (phi r) ⊆ Icc (1 / 2 : ℝ) 5 :=
  closure_minimal (support_phi_subset r) isClosed_Icc

theorem phi_hasCompactSupport (r : ℕ) : HasCompactSupport (phi r) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (tsupport_phi_subset r)

private theorem left_derivative_bound (r j : ℕ) (hj : j ≤ r + 1) (x : ℝ) :
    |iteratedDeriv j (fun t ↦ KernelIntegrals.averagedCutoff r (2 - 2 * t)) x| ≤
      (8 * (r + 1 : ℝ)) ^ j := by
  have heq : (fun t ↦ KernelIntegrals.averagedCutoff r (2 - 2 * t)) =
      (fun t ↦ (fun s ↦ KernelIntegrals.averagedCutoff r (s + 2)) ((-2) * t)) := by
    funext t; congr 1; ring
  have hc : ContDiff ℝ j (fun s ↦ KernelIntegrals.averagedCutoff r (s + 2)) :=
    ((KernelIntegrals.averagedCutoff_contDiff r).comp
      (contDiff_id.add contDiff_const)).of_le (by simp)
  rw [heq, iteratedDeriv_comp_const_mul hc]
  simp only [iteratedDeriv_comp_add_const, abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ (2 : ℝ) ^ j * (4 * (r : ℝ) + 4) ^ j :=
      mul_le_mul_of_nonneg_left (KernelIntegrals.averagedCutoff_derivative_bound r j hj _) (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

private theorem right_derivative_bound (r j : ℕ) (hj : j ≤ r + 1) (x : ℝ) :
    |iteratedDeriv j (fun t ↦ KernelIntegrals.averagedCutoff r (t - 4)) x| ≤
      (8 * (r + 1 : ℝ)) ^ j := by
  rw [iteratedDeriv_comp_sub_const]
  exact (KernelIntegrals.averagedCutoff_derivative_bound r j hj _).trans
    (pow_le_pow_left₀ (by positivity) (by nlinarith) j)

theorem phi_derivative_bound (r j : ℕ) (hj : j ≤ r + 1) (x : ℝ) :
    |iteratedDeriv j (phi r) x| ≤ (16 * (r + 1 : ℝ)) ^ j := by
  have hl : ContDiff ℝ j (fun t ↦ KernelIntegrals.averagedCutoff r (2 - 2 * t)) :=
    ((KernelIntegrals.averagedCutoff_contDiff r).comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))).of_le (by simp)
  have hr : ContDiff ℝ j (fun t ↦ KernelIntegrals.averagedCutoff r (t - 4)) :=
    ((KernelIntegrals.averagedCutoff_contDiff r).comp
      (contDiff_id.sub contDiff_const)).of_le (by simp)
  change |iteratedDeriv j ((fun t ↦ KernelIntegrals.averagedCutoff r (2 - 2 * t)) *
    (fun t ↦ KernelIntegrals.averagedCutoff r (t - 4))) x| ≤ _
  rw [iteratedDeriv_mul hl.contDiffAt hr.contDiffAt]
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1),
        |(j.choose i : ℝ) *
          iteratedDeriv i (fun t ↦ KernelIntegrals.averagedCutoff r (2 - 2 * t)) x *
          iteratedDeriv (j - i) (fun t ↦ KernelIntegrals.averagedCutoff r (t - 4)) x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (8 * (r + 1 : ℝ)) ^ i * (8 * (r + 1 : ℝ)) ^ (j - i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (left_derivative_bound r i (hij.trans hj) x) (Nat.cast_nonneg _))
        (right_derivative_bound r (j - i) (by omega) x) (abs_nonneg _) (by positivity)
    _ = (16 * (r + 1 : ℝ)) ^ j := by
      rw [show 16 * (r + 1 : ℝ) = 8 * (r + 1 : ℝ) + 8 * (r + 1 : ℝ) by ring, add_pow]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem phi_integrable (r : ℕ) : Integrable (phi r) :=
  (phi_contDiff r).continuous.integrable_of_hasCompactSupport (phi_hasCompactSupport r)

theorem phi_integral_nonneg (r : ℕ) : 0 ≤ ∫ t, phi r t :=
  integral_nonneg (fun t ↦ (phi_bounds r t).1)

theorem phi_integral_le_five (r : ℕ) : ∫ t, phi r t ≤ 5 := by
  have hz : ∀ t : ℝ, t ∉ Icc (0 : ℝ) 5 → phi r t = 0 := by
    intro t ht
    by_cases hl : t < 0
    · exact phi_eq_zero_left (by linarith)
    · exact phi_eq_zero_right (by by_contra hh; exact ht ⟨by linarith, by linarith⟩)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hb := norm_setIntegral_le_of_norm_le_const_ae (f := phi r)
    (C := 1) (show volume (Icc (0 : ℝ) 5) < ⊤ by simp)
    (Filter.Eventually.of_forall (fun t ↦ show ‖phi r t‖ ≤ 1 by
      rw [Real.norm_eq_abs, abs_of_nonneg (phi_bounds r t).1]
      exact (phi_bounds r t).2))
  have hb' : ‖∫ t in Icc (0 : ℝ) 5, phi r t‖ ≤ 5 := by simpa using hb
  exact (le_abs_self _).trans hb'

open scoped SchwartzMap FourierTransform

/-- The actual complex-valued Schwartz majorant used by Poisson summation. -/
def schwartzPhi (r : ℕ) : 𝓢(ℝ, ℂ) :=
  ((phi_hasCompactSupport r).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (phi_contDiff r))

@[simp] theorem schwartzPhi_apply (r : ℕ) (t : ℝ) :
    schwartzPhi r t = (phi r t : ℂ) := rfl

theorem schwartzPhi_fourier_bound (r : ℕ) (t : ℝ) : ‖𝓕 (schwartzPhi r) t‖ ≤ 5 := by
  have hb := Real.norm_fourier_le_integral_norm (schwartzPhi r : ℝ → ℂ) t
  have he : (fun x ↦ ‖schwartzPhi r x‖) = phi r := by
    funext x
    simp only [schwartzPhi_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (phi_bounds r x).1]
  exact hb.trans (by rw [he]; exact phi_integral_le_five r)

/-- Derivative order used in the DI Fourier truncation. -/
def order : ℕ := 10 ^ 20

def cutoff : ℝ → ℝ := phi order

theorem cutoff_contDiff : ContDiff ℝ ∞ cutoff := phi_contDiff order

theorem cutoff_derivative_bound (j : ℕ) (hj : j ≤ order) (x : ℝ) :
    |iteratedDeriv j cutoff x| ≤ (16 * (order + 1 : ℝ)) ^ j :=
  phi_derivative_bound order j (hj.trans (Nat.le_succ _)) x

end

end Erdos287.DICutoff
