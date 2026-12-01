import Erdos287.ClassicalDI.FirstPoisson.Euler
import Erdos287.ClassicalDI.FirstPoisson.Weighted

namespace Erdos287.ClassicalDI.FirstPoisson

noncomputable section
open Set MeasureTheory Finset
open Erdos287.PairPrimeMoment
open scoped ContDiff SchwartzMap FourierTransform

theorem real_iteratedDeriv_mul_uniform {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (L : ℕ) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (u : ℝ)
    (hfn : ∀ i ≤ L, ‖iteratedDeriv i f u‖ ≤ C)
    (hgn : ∀ i ≤ L, ‖iteratedDeriv i g u‖ ≤ D)
    {e : ℕ} (he : e ≤ L) :
    ‖iteratedDeriv e (fun x ↦ f x * g x) u‖ ≤ (2 : ℝ) ^ L * C * D := by
  change ‖iteratedDeriv e (f * g) u‖ ≤ _
  rw [iteratedDeriv_mul (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ range (e + 1), (e.choose i : ℝ) * C * D := by
      apply sum_le_sum
      intro i hi
      have hie : i ≤ e := Nat.le_of_lt_succ (mem_range.mp hi)
      simp only [norm_mul, Complex.norm_natCast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hfn i (hie.trans he)) (Nat.cast_nonneg _))
        (hgn (e - i) (by omega)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hC)
    _ = (2 : ℝ) ^ e * C * D := by
      rw [← sum_mul, ← sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose e
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he) hC) hD

theorem twistedPhiFourier_log_decay (r L j : ℕ) (hr : j + L ≤ r + 1)
    (τ a u : ℝ) (hu : -3 ≤ u) {e : ℕ} (he : e ≤ L) :
    ‖iteratedDeriv e (fun v : ℝ ↦ 𝓕 (twistedSchwartzPhi r τ) (a * Real.exp v)) u‖ ≤
      (2 * Real.exp 3) ^ j * eulerBudget r (j + L) τ / (1 + |a|) ^ j := by
  let d := ‖iteratedDeriv e (fun v : ℝ ↦ 𝓕 (twistedSchwartzPhi r τ) (a * Real.exp v)) u‖
  let z := |a * Real.exp u|
  have hE := eulerBudget_nonneg r (j + L) τ
  have hd : d ≤ eulerBudget r (j + L) τ := by
    simpa only [pow_zero, one_mul] using twistedPhiFourier_log_weighted r (j + L) hr τ e 0 (by omega) a u
  have hw : z ^ j * d ≤ eulerBudget r (j + L) τ :=
    twistedPhiFourier_log_weighted r (j + L) hr τ e j (by omega) a u
  have hz : 0 ≤ z := abs_nonneg _
  have hzglobal : (1 + z) ^ j * d ≤ (2 : ℝ) ^ j * eulerBudget r (j + L) τ := by
    by_cases hz1 : z ≤ 1
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith : 1 + z ≤ 2) j)
        (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hd (by positivity))
    · calc
        _ ≤ (2 * z) ^ j * d := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by linarith : 1 + z ≤ 2 * z) j) (norm_nonneg _)
        _ = (2 : ℝ) ^ j * (z ^ j * d) := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)
  have hexp : 1 ≤ Real.exp 3 := Real.one_le_exp_iff.mpr (by norm_num)
  have heu : 1 ≤ Real.exp 3 * Real.exp u := by
    rw [← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by linarith)
  have hscale : 1 + |a| ≤ Real.exp 3 * (1 + z) := by
    have hh := mul_le_mul_of_nonneg_left heu (abs_nonneg a)
    dsimp only [z]
    rw [abs_mul, abs_of_pos (Real.exp_pos u)]
    nlinarith only [hexp, hh]
  apply (le_div_iff₀ (pow_pos (by positivity : 0 < 1 + |a|) j)).mpr
  change d * (1 + |a|) ^ j ≤ _
  calc
    _ ≤ d * (Real.exp 3 * (1 + z)) ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale j) (norm_nonneg _)
    _ = (Real.exp 3) ^ j * ((1 + z) ^ j * d) := by rw [mul_pow]; ring
    _ ≤ (Real.exp 3) ^ j * ((2 : ℝ) ^ j * eulerBudget r (j + L) τ) :=
      mul_le_mul_of_nonneg_left hzglobal (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem firstWindow_derivative_budget (r L : ℕ) (hr : L ≤ r + 1)
    {e : ℕ} (he : e ≤ L) (u : ℝ) :
    ‖iteratedDeriv e (fun x : ℝ ↦ DICutoff.schwartzPhi r (x / 2 + 2)) u‖ ≤
      (16 * (r + 1 : ℝ)) ^ L := by
  let P : ℝ → ℂ := fun x ↦ DICutoff.schwartzPhi r (x + 2)
  have hP : ContDiff ℝ e P := (((DICutoff.schwartzPhi r).smooth ⊤).comp
    (contDiff_id.add contDiff_const)).of_le (by simp)
  have hh : (fun x : ℝ ↦ DICutoff.schwartzPhi r (x / 2 + 2)) =
      fun x ↦ P ((1 / 2 : ℝ) * x) := by
    funext x; dsimp [P]; congr 1; ring
  rw [hh, iteratedDeriv_comp_const_smul hP (1 / 2 : ℝ)]
  simp only [P, iteratedDeriv_comp_add_const, norm_smul, Real.norm_eq_abs, abs_pow,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ (1 / 2 : ℝ) ^ e * (16 * (r + 1 : ℝ)) ^ e :=
      mul_le_mul_of_nonneg_left (DICutoff.schwartzPhi_derivative_bound r e (by omega) _) (by positivity)
    _ ≤ (16 * (r + 1 : ℝ)) ^ e := mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
    _ ≤ _ := pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) r; linarith) he

def profileBudget (r L j : ℕ) (τ : ℝ) : ℝ :=
  9 * (2 : ℝ) ^ L * (16 * (r + 1 : ℝ)) ^ L *
    (2 * Real.exp 3) ^ j * eulerBudget r (j + L) τ

theorem firstProfile_derivative_decay (r L j : ℕ) (hr : j + L ≤ r + 1)
    (τ a u : ℝ) {e : ℕ} (he : e ≤ L) :
    ‖iteratedDeriv e (typeIFirstFourierProfile r τ a) u‖ ≤
      (profileBudget r L j τ / 9) / (1 + |a|) ^ j := by
  by_cases hu : u ∈ Icc (-3 : ℝ) 6
  · have hw : ContDiff ℝ ∞ (fun x : ℝ ↦ DICutoff.schwartzPhi r (x / 2 + 2)) :=
      ((DICutoff.schwartzPhi r).smooth ⊤).comp ((contDiff_id.div_const 2).add contDiff_const)
    have hf : ContDiff ℝ ∞ (fun x : ℝ ↦ 𝓕 (twistedSchwartzPhi r τ) (a * Real.exp x)) :=
      ((𝓕 (twistedSchwartzPhi r τ)).smooth ⊤).comp (contDiff_const.mul Real.contDiff_exp)
    apply (real_iteratedDeriv_mul_uniform hw hf L (by positivity) (by unfold eulerBudget; positivity) u
      (fun i hi ↦ firstWindow_derivative_budget r L (by omega) hi u)
      (fun i hi ↦ twistedPhiFourier_log_decay r L j hr τ a u hu.1 hi) he).trans_eq
    unfold profileBudget
    ring
  · rw [typeIFirstFourierProfile_derivative_zero r e τ a hu, norm_zero]
    unfold profileBudget eulerBudget
    positivity

theorem firstProfile_derivative_l1_decay (r L j : ℕ) (hr : j + L ≤ r + 1)
    (τ a : ℝ) {e : ℕ} (he : e ≤ L) :
    (∫ u : ℝ, ‖iteratedDeriv e (typeIFirstFourierSchwartz r τ a : ℝ → ℂ) u‖) ≤
      profileBudget r L j τ / (1 + |a|) ^ j := by
  have hz : ∀ u : ℝ, u ∉ Icc (-3 : ℝ) 6 →
      ‖iteratedDeriv e (typeIFirstFourierSchwartz r τ a : ℝ → ℂ) u‖ = 0 := by
    intro u hu
    change ‖iteratedDeriv e (typeIFirstFourierProfile r τ a) u‖ = 0
    rw [typeIFirstFourierProfile_derivative_zero r e τ a hu, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _u in Icc (-3 : ℝ) 6, (profileBudget r L j τ / 9) / (1 + |a|) ^ j := by
      apply setIntegral_mono_on (schwartz_iteratedDeriv_integrable _ e).norm.integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro u hu
      exact firstProfile_derivative_decay r L j hr τ a u he
    _ = _ := by norm_num; ring

theorem firstDensity_weighted_l1_decay (r w j : ℕ) (hr : j + (w + 2) ≤ r + 1)
    (τ a : ℝ) :
    (∫ t : ℝ, (1 + |t|) ^ w * ‖typeIFirstMellinDensity r τ a t‖) ≤
      (2 : ℝ) ^ (w + 1) * profileBudget r (w + 2) j τ * Real.pi / (1 + |a|) ^ j := by
  apply (fourier_weighted_l1_bound (typeIFirstFourierSchwartz r τ a) w
    (fun t ↦ (Real.norm_fourier_le_integral_norm _ _).trans (by
      simpa only [iteratedDeriv_zero] using firstProfile_derivative_l1_decay r (w + 2) j hr τ a (e := 0) (by omega)))
    (fun t ↦ (schwartz_fourier_weighted_bound _ (w + 2) t).trans
      (firstProfile_derivative_l1_decay r (w + 2) j hr τ a (e := w + 2) (by omega)))).trans_eq
  ring

end
end Erdos287.ClassicalDI.FirstPoisson
