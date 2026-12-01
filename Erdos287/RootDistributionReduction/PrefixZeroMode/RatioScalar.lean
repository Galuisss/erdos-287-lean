import Erdos287.RootDistributionReduction.PrefixZeroMode.RatioMean

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage
open scoped Classical

theorem ratioError_mul_right (s t : Finset ℕ) (a b : ℕ → ℂ) (c : ℂ) (q : ℕ) (ρ : (ZMod q)ˣ) :
    ratioError s t a (fun n ↦ c * b n) q ρ = c * ratioError s t a b q ρ := by
  rw [ratioError_eq_kernel, ratioError_eq_kernel]
  simp only [mul_sum]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  ring

theorem ratioMean_mul_right_le (a b : ℕ → ℂ) (c : ℂ) (M H : ℕ) :
    ratioMean a (fun n ↦ c * b n) M H ≤ ‖c‖ * ratioMean a b M H := by
  calc
    _ ≤ ∑ q ∈ Icc 1 H, ‖c‖ * maximalRatioError a b M q := by
      apply sum_le_sum
      intro q hq
      letI : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
      change (⨆ ρ : (ZMod q)ˣ, ‖ratioError (Icc 1 M) (Icc 1 M) a (fun n ↦ c * b n) q ρ‖) ≤ _
      apply ciSup_le
      intro ρ
      rw [ratioError_mul_right, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_ratioError_le_maximal a b M q ρ) (norm_nonneg c)
    _ = _ := by simp only [ratioMean, mul_sum]

theorem characterSum_mul_left (s : Finset ℕ) (b : ℕ → ℂ) (c : ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    characterSum s (fun n ↦ c * b n) χ = c * characterSum s b χ := by
  simp only [characterSum, mul_sum, mul_assoc]

end

end Erdos287.PairPrimeMoment
