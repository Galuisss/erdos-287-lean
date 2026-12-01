import Erdos287.BesselSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Pi.Bounds

/-! Explicit estimates for the actual real Gamma function near order zero. -/

namespace Erdos287.BesselOrder

noncomputable section

open scoped Topology

/-- The real logarithm of the Gamma function. -/
def logGamma (s : ℝ) : ℝ := Real.log (Real.Gamma s)

/-- The logarithmic derivative of the actual Gamma function. -/
def psi (s : ℝ) : ℝ := deriv logGamma s

lemma differentiableAt_logGamma {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ logGamma s :=
  (Real.differentiableAt_Gamma (fun n ↦ by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)).log (Real.Gamma_pos_of_pos hs).ne'

lemma psi_eq {s : ℝ} (hs : 0 < s) :
    psi s = deriv Real.Gamma s / Real.Gamma s := by
  exact deriv.log (Real.differentiableAt_Gamma (fun n ↦ by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)) (Real.Gamma_pos_of_pos hs).ne'

lemma monotoneOn_psi : MonotoneOn psi (Set.Ioi 0) :=
  Real.convexOn_log_Gamma.monotoneOn_deriv (fun _ hs ↦ differentiableAt_logGamma hs)

lemma psi_one_half : psi (1 / 2) = -Real.eulerMascheroniConstant - 2 * Real.log 2 := by
  rw [psi_eq (by norm_num), Real.hasDerivAt_Gamma_one_half.deriv, Real.Gamma_one_half_eq]
  have hp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
  ring

lemma psi_two : psi 2 = 1 - Real.eulerMascheroniConstant := by
  have hd := Real.deriv_Gamma_nat 1
  norm_num [harmonic_succ] at hd
  rw [psi_eq (by norm_num), hd]
  norm_num [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  ring

/-- A uniform numerical estimate obtained from convexity of `log Gamma`. -/
theorem abs_psi_le_three {s : ℝ} (hs : 1 / 2 ≤ s) (hs' : s ≤ 2) : |psi s| ≤ 3 := by
  have hlo := monotoneOn_psi (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0)
    (by change 0 < s; linarith) hs
  have hhi := monotoneOn_psi (by change 0 < s; linarith)
    (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) hs'
  rw [psi_one_half] at hlo
  rw [psi_two] at hhi
  have hglo := Real.one_half_lt_eulerMascheroniConstant
  have hghi := Real.eulerMascheroniConstant_lt_two_thirds
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The source's `|∂z log Γ(1+z)| ≤ 3` on the real order strip. -/
theorem abs_psi_one_add_le_three {z : ℝ} (hz : -(1 / 4 : ℝ) ≤ z) (hz' : z ≤ 1 / 4) :
    |psi (1 + z)| ≤ 3 :=
  abs_psi_le_three (by linarith) (by linarith)

/-- The Gamma factor is at most two throughout a larger interval than the source needs. -/
theorem Gamma_le_two {s : ℝ} (hs : 1 / 2 ≤ s) (hs' : s ≤ 2) : Real.Gamma s ≤ 2 := by
  have h := Real.convexOn_Gamma.le_max_of_mem_Icc
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) (show s ∈ Set.Icc (1 / 2) 2 from ⟨hs, hs'⟩)
  apply h.trans
  rw [max_le_iff, Real.Gamma_one_half_eq]
  constructor
  · exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by nlinarith [Real.pi_lt_four]⟩
  · norm_num [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]

end
end Erdos287.BesselOrder
