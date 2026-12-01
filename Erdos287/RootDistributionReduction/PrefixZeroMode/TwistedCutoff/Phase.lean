import Erdos287.DICutoff.Fourier
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set
open scoped ContDiff

def physicalLogPhase (τ x : ℝ) : ℂ := Complex.exp (Complex.I * τ * (Real.log x : ℂ))

theorem physicalLogPhase_norm (τ x : ℝ) : ‖physicalLogPhase τ x‖ = 1 := by
  rw [physicalLogPhase, Complex.norm_exp]
  simp [Complex.mul_re]

theorem physicalLogPhase_contDiffAt (τ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (physicalLogPhase τ) x := by
  have hl : ContDiffAt ℝ ∞ (fun y : ℝ ↦ (Real.log y : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (Real.contDiffAt_log.mpr hx)
  exact Complex.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul hl)

theorem physicalLogPhase_hasDerivAt (τ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (physicalLogPhase τ) (Complex.I * τ * (x : ℂ)⁻¹ * physicalLogPhase τ x) x := by
  have hd := (((Real.hasDerivAt_log hx).ofReal_comp).const_mul (Complex.I * (τ : ℂ))).cexp
  unfold physicalLogPhase
  simpa only [Complex.ofReal_inv, mul_assoc, mul_left_comm, mul_comm] using hd

def logPhaseDerivativeCoefficient (τ : ℝ) (n : ℕ) : ℂ :=
  ∏ j ∈ range n, (Complex.I * τ - (j : ℂ))

theorem physicalLogPhase_iteratedDeriv (τ : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (physicalLogPhase τ) x =
      logPhaseDerivativeCoefficient τ n * (x : ℂ) ^ (-(n : ℤ)) * physicalLogPhase τ x := by
  induction n generalizing x with
  | zero => simp [logPhaseDerivativeCoefficient]
  | succ n ih =>
    have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have he : iteratedDeriv n (physicalLogPhase τ) =ᶠ[nhds x]
        (fun y : ℝ ↦ logPhaseDerivativeCoefficient τ n * (y : ℂ) ^ (-(n : ℤ)) * physicalLogPhase τ y) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ih hy
    have hp := ((hasDerivAt_zpow (-(n : ℤ)) (x : ℂ) (Or.inl hxC)).comp_ofReal).const_mul
      (logPhaseDerivativeCoefficient τ n)
    have hd := hp.mul (physicalLogPhase_hasDerivAt τ hx.ne')
    change HasDerivAt (fun y : ℝ ↦ logPhaseDerivativeCoefficient τ n *
      (y : ℂ) ^ (-(n : ℤ)) * physicalLogPhase τ y) _ x at hd
    rw [iteratedDeriv_succ, he.deriv_eq, hd.deriv]
    have hz : (x : ℂ) ^ (-(n : ℤ)) * (x : ℂ)⁻¹ = (x : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hxC]
      congr 1
      omega
    have hz' : (x : ℂ) ^ (-(n : ℤ) - 1) = (x : ℂ) ^ (-(n : ℤ)) * (x : ℂ)⁻¹ := by
      rw [← zpow_neg_one, ← zpow_add₀ hxC]
      congr 1
    rw [hz']
    simp only [logPhaseDerivativeCoefficient, prod_range_succ, Int.cast_neg, Int.cast_natCast]
    rw [← hz]
    ring

theorem physicalLogPhase_derivative_bound (τ : ℝ) {x : ℝ} (hx : (1 / 2 : ℝ) ≤ x)
    (n : ℕ) (hn : n ≤ 12) :
    ‖iteratedDeriv n (physicalLogPhase τ) x‖ ≤ (24 * (1 + |τ|)) ^ n := by
  have hx0 : 0 < x := by linarith
  have hxC : ‖(x : ℂ)⁻¹‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact (inv_le_comm₀ hx0 (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  have hcoef : ‖logPhaseDerivativeCoefficient τ n‖ ≤ (12 * (1 + |τ|)) ^ n := by
    rw [logPhaseDerivativeCoefficient, norm_prod]
    calc
      _ ≤ ∏ _j ∈ range n, (12 * (1 + |τ|)) := by
        apply prod_le_prod₀ (fun j hj ↦ norm_nonneg _)
        intro j hj
        have hjn := mem_range.mp hj
        have hτ : ‖Complex.I * (τ : ℂ)‖ = |τ| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have hh := norm_sub_le (Complex.I * (τ : ℂ)) (j : ℂ)
        rw [hτ, Complex.norm_natCast] at hh
        have hjR : (j : ℝ) ≤ 12 := by exact_mod_cast (show j ≤ 12 by omega)
        nlinarith [abs_nonneg τ]
      _ = _ := by simp
  rw [physicalLogPhase_iteratedDeriv τ n hx0, norm_mul, norm_mul, physicalLogPhase_norm,
    mul_one, zpow_neg, zpow_natCast, norm_inv, norm_pow]
  calc
    _ ≤ (12 * (1 + |τ|)) ^ n * (2 : ℝ) ^ n := by
      apply mul_le_mul hcoef
      · simpa only [norm_inv, inv_pow] using pow_le_pow_left₀ (norm_nonneg _) hxC n
      · positivity
      · positivity
    _ = _ := by rw [← mul_pow]; congr 1; ring

end

end Erdos287.PairPrimeMoment
