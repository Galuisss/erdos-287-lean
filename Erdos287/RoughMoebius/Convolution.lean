import Erdos287.RoughMoebius.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Erdos287.Perron.Moebius
import BombieriVinogradov.Assembly.VaughanMeanValue.Hyperbola

/-! Character twists and exact finite rearrangement of the rough Möbius convolution. -/

noncomputable section

open ArithmeticFunction Complex Real Finset
open scoped ArithmeticFunction.Moebius

namespace Erdos287.RoughMoebius

variable {q : ℕ} (P : Finset ℕ) (χ : DirichletCharacter ℂ q)

def roughTwist (n : ℕ) : ℂ := χ n * (μ n : ℂ) * (roughIndicator P n : ℂ)

def smoothTwist (d : ℕ) : ℂ := χ d * (smoothIndicator P d : ℂ)

def roughSum (T : ℝ) : ℂ := ∑ n ∈ Icc 1 ⌊T⌋₊, roughTwist P χ n

lemma roughTwist_eq_divisor_sum (n : ℕ) :
    roughTwist P χ n = ∑ z ∈ n.divisorsAntidiagonal,
      smoothTwist P χ z.1 * Perron.moebiusTwist χ z.2 := by
  have hInt : ∑ z ∈ n.divisorsAntidiagonal, smoothIndicator P z.1 * μ z.2 = μ n * roughIndicator P n := by
    change (smoothIndicator P * (μ : ArithmeticFunction ℤ)) n = _
    rw [mul_comm, moebius_convolution_smooth, ArithmeticFunction.pmul_apply]
  have hIntC : ∑ z ∈ n.divisorsAntidiagonal, (smoothIndicator P z.1 : ℂ) * (μ z.2 : ℂ) =
      (μ n : ℂ) * (roughIndicator P n : ℂ) := by exact_mod_cast hInt
  calc roughTwist P χ n = χ n * ∑ z ∈ n.divisorsAntidiagonal,
        (smoothIndicator P z.1 : ℂ) * (μ z.2 : ℂ) := by rw [hIntC]; dsimp [roughTwist]; ring
       _ = _ := by
         rw [Finset.mul_sum]
         apply sum_congr rfl
         intro z hz
         have hp := (Nat.mem_divisorsAntidiagonal.mp hz).1
         rw [← hp]
         have hc : χ (z.1 * z.2 : ℕ) = χ z.1 * χ z.2 := by simp [Nat.cast_mul, map_mul]
         rw [hc]
         dsimp [smoothTwist, Perron.moebiusTwist]
         ring

/-- The finite rough sum is the actual smooth-divisor convolution of the Möbius sums. -/
theorem roughSum_eq_convolution (T : ℝ) :
    roughSum P χ T = ∑ d ∈ Icc 1 ⌊T⌋₊, smoothTwist P χ d * Perron.moebiusSum χ (T / d) := by
  unfold roughSum
  simp_rw [roughTwist_eq_divisor_sum]
  rw [BombieriVinogradov.VaughanMeanValue.sum_divisorsAntidiagonal_Icc_eq_hyperbola
    (fun d m ↦ smoothTwist P χ d * Perron.moebiusTwist χ m) ⌊T⌋₊]
  apply sum_congr rfl
  intro d _
  rw [← Finset.mul_sum]
  simp only [Perron.moebiusSum, Nat.floor_div_natCast]

end Erdos287.RoughMoebius
