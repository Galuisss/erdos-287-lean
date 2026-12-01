import Erdos287.MangoldtPerron.Contour
import Erdos287.MangoldtPerron.Budget

/-! Explicit individual Dirichlet-character Mangoldt sums, including the principal term. -/

noncomputable section

open Complex Real MeasureTheory Filter Topology

namespace Erdos287.MangoldtPerron

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma norm_smoothedPsi_main_error {T : ℝ} (hT : Real.exp 128 ≤ T) (hq : (q : ℝ) ≤ T) :
    ‖smoothedPsi χ (MangoldtKernel.primeWidth T) T - ((if χ = 1 then 1 else 0) : ℂ) * T‖ ≤
      2 * T ^ (31 / 32 : ℝ) + 20000000000 * T ^ (31 / 32 : ℝ) * Real.log T := by
  have hTone : 1 ≤ T := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 128)).trans hT
  have hTpos : 0 < T := zero_lt_one.trans_le hTone
  have hh := MangoldtKernel.primeWidth_pos hTpos
  have hhsmall := MangoldtKernel.primeWidth_le hTone
  have hδ : ‖((if χ = 1 then 1 else 0) : ℂ)‖ ≤ 1 := by split_ifs <;> norm_num
  have hIdentity : smoothedPsi χ (MangoldtKernel.primeWidth T) T -
      ((if χ = 1 then 1 else 0) : ℂ) * T =
      ((if χ = 1 then 1 else 0) : ℂ) *
        ((T : ℂ) * Perron.boxKernel (MangoldtKernel.primeWidth T) 1 ^ 4 - 1 - T) -
      Perron.verticalIntegral (MangoldtKernel.integrand χ T (MangoldtKernel.primeWidth T)) 2 := by
    rw [smoothedPsi_formula χ hh hhsmall hTone]
    ring
  rw [hIdentity]
  have hPole := norm_pole_main_sub_le hh hTpos.le
  have hCorr := MangoldtKernel.norm_error_contour_le χ hT hq
  calc
    _ ≤ ‖((if χ = 1 then 1 else 0) : ℂ) *
          ((T : ℂ) * Perron.boxKernel (MangoldtKernel.primeWidth T) 1 ^ 4 - 1 - T)‖ +
          ‖Perron.verticalIntegral (MangoldtKernel.integrand χ T (MangoldtKernel.primeWidth T)) 2‖ :=
        norm_sub_le _ _
    _ ≤ 1 * (T * (Real.exp (4 * MangoldtKernel.primeWidth T) - 1) + 1) +
          20000000000 * T ^ (31 / 32 : ℝ) * Real.log T := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul hδ hPole (norm_nonneg _) zero_le_one) hCorr
    _ ≤ _ := by
        simp only [one_mul]
        exact add_le_add (endpoint_loss_le hTone) le_rfl

/-- Uniform explicit individual progression input, for every Dirichlet character. -/
theorem psi_error_bound {T : ℝ} (hT : Real.exp 128 ≤ T) (hq : (q : ℝ) ≤ T) :
    ‖psi χ T - (if χ = 1 then (T : ℂ) else 0)‖ ≤
      1000000000000 * T ^ (31 / 32 : ℝ) * (1 + Real.log T) ^ 2 := by
  have hTone : 1 ≤ T := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 128)).trans hT
  have hTpos : 0 < T := zero_lt_one.trans_le hTone
  have hh := MangoldtKernel.primeWidth_pos hTpos
  have hhsmall := MangoldtKernel.primeWidth_le hTone
  have hlog : 0 ≤ Real.log T := Real.log_nonneg hTone
  have hdiff : 0 ≤ Real.exp (4 * MangoldtKernel.primeWidth T) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hLoss : 0 ≤ T * (Real.exp (4 * MangoldtKernel.primeWidth T) - 1) + 1 := by positivity
  have hUn : ‖psi χ T - smoothedPsi χ (MangoldtKernel.primeWidth T) T‖ ≤
      (2 * T ^ (31 / 32 : ℝ)) * (1 + Real.log T) := by
    rw [norm_sub_rev]
    apply (norm_smoothedPsi_sub_le χ hh.le hTone).trans
    calc
      _ ≤ (Real.log T + 1) * (2 * T ^ (31 / 32 : ℝ)) :=
        mul_le_mul (log_endpoint_le hTone) (endpoint_loss_le hTone) hLoss (by linarith)
      _ = _ := by ring
  have hSm := norm_smoothedPsi_main_error χ hT hq
  have hmain : ((if χ = 1 then 1 else 0) : ℂ) * T = if χ = 1 then (T : ℂ) else 0 := by
    split_ifs <;> simp
  rw [← hmain]
  have hTriangle : ‖psi χ T - ((if χ = 1 then 1 else 0) : ℂ) * T‖ ≤
      ‖psi χ T - smoothedPsi χ (MangoldtKernel.primeWidth T) T‖ +
      ‖smoothedPsi χ (MangoldtKernel.primeWidth T) T - ((if χ = 1 then 1 else 0) : ℂ) * T‖ := by
    rw [show psi χ T - ((if χ = 1 then 1 else 0) : ℂ) * T =
      (psi χ T - smoothedPsi χ (MangoldtKernel.primeWidth T) T) +
      (smoothedPsi χ (MangoldtKernel.primeWidth T) T - ((if χ = 1 then 1 else 0) : ℂ) * T) by ring]
    exact norm_add_le _ _
  have hBudget := combined_budget hTone
  linarith

/-- The same estimate with the actual finite character-Mangoldt sum expanded. -/
theorem mangoldt_partialSum_bound {T : ℝ} (hT : Real.exp 128 ≤ T) (hq : (q : ℝ) ≤ T) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊T⌋₊, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) -
      (if χ = 1 then (T : ℂ) else 0)‖ ≤
      1000000000000 * T ^ (31 / 32 : ℝ) * (1 + Real.log T) ^ 2 := by
  simpa [psi, mangoldtTwist] using psi_error_bound χ hT hq

end Erdos287.MangoldtPerron
