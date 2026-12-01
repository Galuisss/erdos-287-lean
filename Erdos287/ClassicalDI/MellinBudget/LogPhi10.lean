import Erdos287.ClassicalDI.MellinBudget.Fourier8
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Budget

namespace Erdos287.ClassicalDI.MellinBudget

noncomputable section

open Set MeasureTheory PairPrimeMoment
open scoped SchwartzMap FourierTransform ContDiff

attribute [local irreducible] DICutoff.order fixedSourceConstant

theorem logPhi_derivative_fixed {j : ℕ} (hj : j ≤ 10) (u : ℝ) :
    ‖iteratedDeriv j (typeISecondLogPhiSchwartz DICutoff.order : ℝ → ℂ) u‖ ≤
      fixedSourceConstant := by
  by_cases hu : u ∈ Icc (-1 : ℝ) 4
  · let F := Real.exp
    let G := (DICutoff.schwartzPhi DICutoff.order : ℝ → ℂ)
    have hF : ContDiff ℝ ∞ F := Real.contDiff_exp
    have hG : ContDiff ℝ ∞ G := (DICutoff.schwartzPhi DICutoff.order).smooth ⊤
    have he : Real.exp u ≤ 81 := by
      apply (Real.exp_le_exp.mpr hu.2).trans
      have hh := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 4
      norm_num [Real.exp_one_pow] at hh ⊢
      exact hh
    have hc (i : ℕ) (hi : i ≤ j) :
        ‖iteratedFDeriv ℝ i G (F u)‖ ≤
          (16 * (DICutoff.order + 1 : ℝ)) ^ j := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (DICutoff.schwartzPhi_derivative_bound DICutoff.order i
        (hi.trans (hj.trans (by norm_num [DICutoff.order]))) _).trans
          (pow_le_pow_right₀ (by norm_num [DICutoff.order]) hi)
    have hd (i : ℕ) (hi : 1 ≤ i) (_hij : i ≤ j) :
        ‖iteratedFDeriv ℝ i F u‖ ≤ (82 : ℝ) ^ i := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      change ‖iteratedDeriv i Real.exp u‖ ≤ _
      rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos u)]
      exact he.trans ((by norm_num : (81 : ℝ) ≤ 82).trans
        (le_self_pow₀ (by norm_num) (by omega)))
    have hh := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) hG hF
      (by simp : (j : ℕ∞ω) ≤ ∞) u hc hd
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hh
    apply hh.trans
    calc
      _ ≤ ((10).factorial : ℝ) *
          (16 * (DICutoff.order + 1 : ℝ)) ^ (10 : ℕ) * 82 ^ (10 : ℕ) := by
        apply mul_le_mul
        · exact mul_le_mul (by exact_mod_cast Nat.factorial_le hj)
            (pow_le_pow_right₀ (by norm_num [DICutoff.order]) hj)
            (by positivity) (by positivity)
        · exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 82) hj
        · positivity
        · positivity
      _ ≤ fixedSourceConstant := by norm_num [DICutoff.order, fixedSourceConstant]
  · rw [typeISecondLogPhi_derivative_zero DICutoff.order j hu, norm_zero]
    exact zero_le_one.trans fixedSourceConstant_one_le

theorem logPhi_derivative_l1_fixed {j : ℕ} (hj : j ≤ 10) :
    (∫ u : ℝ, ‖iteratedDeriv j
      (typeISecondLogPhiSchwartz DICutoff.order : ℝ → ℂ) u‖) ≤
        fixedSourceConstant ^ 2 := by
  have hz (u : ℝ) (hu : u ∉ Icc (-1 : ℝ) 4) :
      ‖iteratedDeriv j
        (typeISecondLogPhiSchwartz DICutoff.order : ℝ → ℂ) u‖ = 0 := by
    rw [typeISecondLogPhi_derivative_zero DICutoff.order j hu, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _u in Icc (-1 : ℝ) 4, fixedSourceConstant :=
      setIntegral_mono_on (schwartz_iteratedDeriv_integrable _ j).norm.integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
        (fun u _ ↦ logPhi_derivative_fixed hj u)
    _ = 5 * fixedSourceConstant := by norm_num
    _ ≤ fixedSourceConstant ^ 2 := by
      have hC : (5 : ℝ) ≤ fixedSourceConstant := by norm_num [fixedSourceConstant]
      nlinarith [fixedSourceConstant_one_le]

theorem logPhiDensity_weighted8_envelope (t : ℝ) :
    (1 + |t|) ^ 8 * ‖typeISecondLogPhiDensity DICutoff.order t‖ ≤
      (2 : ℝ) ^ 9 * fixedSourceConstant ^ 2 / (1 + t ^ 2) := by
  apply fourier_weighted8_envelope
  · intro s
    apply (Real.norm_fourier_le_integral_norm _ _).trans
    simpa only [iteratedDeriv_zero] using
      logPhi_derivative_l1_fixed (j := 0) (by norm_num)
  · intro s
    exact (schwartz_fourier_weighted_bound _ 10 s).trans
      (logPhi_derivative_l1_fixed (j := 10) (by norm_num))

theorem logPhiDensity_weighted8_integrable :
    Integrable (fun t : ℝ ↦
      (1 + |t|) ^ 8 * ‖typeISecondLogPhiDensity DICutoff.order t‖) :=
  fourier_weighted8_integrable _

theorem logPhiDensity_weighted8_l1_bound :
    (∫ t : ℝ, (1 + |t|) ^ 8 * ‖typeISecondLogPhiDensity DICutoff.order t‖) ≤
      (2 : ℝ) ^ 9 * fixedSourceConstant ^ 2 * Real.pi := by
  apply fourier_weighted8_l1_bound
  · intro s
    apply (Real.norm_fourier_le_integral_norm _ _).trans
    simpa only [iteratedDeriv_zero] using
      logPhi_derivative_l1_fixed (j := 0) (by norm_num)
  · intro s
    exact (schwartz_fourier_weighted_bound _ 10 s).trans
      (logPhi_derivative_l1_fixed (j := 10) (by norm_num))

end

end Erdos287.ClassicalDI.MellinBudget
