import Erdos287.KuznetsovRadial.SameSignTestResidues
import Erdos287.BesselSeries.FactorialBounds
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-! The genuine odd-J Neumann part and its absolute, locally uniform convergence. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform BesselSeries
open scoped Topology

set_option maxHeartbeats 1800000

lemma norm_nativeJ_nat_argument (n : ℕ) (z : ℂ) :
    ‖Complex.besselJ (n : ℂ) z‖ ≤
      (‖z‖ / 2) ^ n / (n.factorial : ℝ) * Real.exp (‖z‖ ^ 2 / 3) := by
  have hν : -(1 / 4 : ℝ) ≤ (n : ℂ).re := by
    simp only [Complex.natCast_re]
    have hn := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hν' : -(1 / 2 : ℝ) ≤ (n : ℂ).re := by linarith
  let w := -(z / 2) ^ 2
  have hw : 4 * ‖w‖ / 3 = ‖z‖ ^ 2 / 3 := by
    simp only [w, norm_neg, norm_pow, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    ring
  have hcoeff (j : ℕ) : ‖term w (n : ℂ) j‖ ≤ (‖z‖ ^ 2 / 3) ^ j / (j.factorial : ℝ) := by
    have hh := norm_term_le_factorial hν w j
    rw [hw] at hh
    apply hh.trans
    have hj : (1 : ℝ) ≤ j.factorial := by
      exact_mod_cast (show 1 ≤ j.factorial by have hh := Nat.factorial_pos j; omega)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have hsum : ‖∑' j : ℕ, term w (n : ℂ) j‖ ≤ Real.exp (‖z‖ ^ 2 / 3) := by
    apply (norm_tsum_le_tsum_norm (summable_norm_term_all hν' w)).trans
    have hh := (summable_norm_term_all hν' w).tsum_le_tsum hcoeff
      (Real.summable_pow_div_factorial (‖z‖ ^ 2 / 3))
    have he : (∑' j : ℕ, (‖z‖ ^ 2 / 3) ^ j / (j.factorial : ℝ)) = Real.exp (‖z‖ ^ 2 / 3) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (‖z‖ ^ 2 / 3)).tsum_eq
    exact hh.trans_eq he
  rw [Complex.besselJ, regularized_eq_tsum hν', Complex.cpow_natCast, Complex.Gamma_nat_eq_factorial,
    norm_mul, norm_pow, norm_div, norm_div, Complex.norm_natCast]
  norm_num only [show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum (by positivity)) (by positivity)).trans_eq
  ring

def neumannTerm {Y : ℝ} (g : LogTest Y) (n : ℕ) (z : ℂ) : ℂ :=
  (2 * (n : ℂ)) * holomorphicTransform g.physical n * Complex.besselJ (n : ℂ) z

def neumannProjection {Y : ℝ} (g : LogTest Y) (z : ℂ) : ℂ :=
  ∑' k : ℕ, neumannTerm g (2 * k + 1) z

lemma norm_holomorphicTransform_le_budget {Y : ℝ} (g : LogTest Y) (n : ℕ) :
    ‖holomorphicTransform g.physical n‖ ≤ 2 * derivativeBudget g := by
  apply (holomorphicTransform_upper g n).trans
  have hD := derivativeBudget_nonneg g
  have hp : (1 / 100 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hn : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast (show 1 ≤ n.factorial by have hh := Nat.factorial_pos n; omega)
  calc
    _ ≤ (2 * derivativeBudget g) / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    _ ≤ _ := div_le_self (by positivity) hn

lemma norm_neumannTerm_le {Y : ℝ} (g : LogTest Y) {R : ℝ} (hR : 0 ≤ R)
    (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖neumannTerm g n z‖ ≤
      (4 * derivativeBudget g * Real.exp (R ^ 2 / 3)) * (2 * R) ^ n / (n.factorial : ℝ) := by
  have hD := derivativeBudget_nonneg g
  have hJ : ‖Complex.besselJ (n : ℂ) z‖ ≤ R ^ n / (n.factorial : ℝ) * Real.exp (R ^ 2 / 3) := by
    apply (norm_nativeJ_nat_argument n z).trans
    gcongr
    · exact (div_le_self (norm_nonneg z) (by norm_num : (1 : ℝ) ≤ 2)).trans hz
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  rw [neumannTerm, norm_mul, norm_mul, norm_mul, Complex.norm_natCast]
  norm_num only [show ‖(2 : ℂ)‖ = 2 by norm_num]
  calc
    _ ≤ (2 * (n : ℝ)) * (2 * derivativeBudget g) *
        (R ^ n / (n.factorial : ℝ) * Real.exp (R ^ 2 / 3)) := by
      gcongr
      exact norm_holomorphicTransform_le_budget g n
    _ ≤ (2 * (2 : ℝ) ^ n) * (2 * derivativeBudget g) *
        (R ^ n / (n.factorial : ℝ) * Real.exp (R ^ 2 / 3)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

theorem summable_norm_neumannProjection {Y : ℝ} (g : LogTest Y) (z : ℂ) :
    Summable (fun k : ℕ => ‖neumannTerm g (2 * k + 1) z‖) := by
  have hs : Summable (fun n : ℕ =>
      (4 * derivativeBudget g * Real.exp (‖z‖ ^ 2 / 3)) * (2 * ‖z‖) ^ n / (n.factorial : ℝ)) := by
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (2 * ‖z‖)).mul_left
      (4 * derivativeBudget g * Real.exp (‖z‖ ^ 2 / 3))
  have hodd : Function.Injective (fun k : ℕ => 2 * k + 1) := by
    intro a b h
    change 2 * a + 1 = 2 * b + 1 at h
    omega
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_neumannTerm_le g (norm_nonneg z) _ le_rfl)
    (hs.comp_injective hodd)

theorem summableLocallyUniformly_neumannProjection {Y : ℝ} (g : LogTest Y) :
    SummableLocallyUniformlyOn (fun k : ℕ => neumannTerm g (2 * k + 1)) (univ : Set ℂ) := by
  apply SummableLocallyUniformlyOn_of_locally_bounded isOpen_univ
  intro K _ hK
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_le
  let b : ℕ → ℝ := fun n => (4 * derivativeBudget g * Real.exp (R ^ 2 / 3)) *
    (2 * R) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)
  have hs : Summable b := by
    have hh : Summable (fun n : ℕ => (4 * derivativeBudget g * Real.exp (R ^ 2 / 3)) *
        (2 * R) ^ n / (n.factorial : ℝ)) := by
      simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (2 * R)).mul_left
        (4 * derivativeBudget g * Real.exp (R ^ 2 / 3))
    exact hh.comp_injective (by intro a b h; change 2 * a + 1 = 2 * b + 1 at h; omega)
  exact ⟨b, hs, fun n z hz => norm_neumannTerm_le g hR.le _ (hbound z hz)⟩

/-- The actual discrete odd-J contribution is an entire function of physical argument. -/
theorem differentiable_neumannProjection {Y : ℝ} (g : LogTest Y) : Differentiable ℂ (neumannProjection g) := by
  apply differentiableOn_univ.mp
  apply (summableLocallyUniformly_neumannProjection g).differentiableOn isOpen_univ
  intro k z _
  have hJ : DifferentiableAt ℂ (Complex.besselJ ((2 * k + 1 : ℕ) : ℂ)) z := by
    simpa only [Int.cast_natCast] using (Complex.analyticAt_besselJ_int (2 * k + 1 : ℕ) z).differentiableAt
  exact hJ.const_mul _

end

end Erdos287.KuznetsovRadial
