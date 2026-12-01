import Erdos287.RootDistributionReduction.PrefixZeroMode.MaskExpansion
import Erdos287.RootDistributionReduction.PrefixZeroMode.RatioMean
import Erdos287.RootDistributionReduction.PrefixZeroMode.FibreNonnegative
import Erdos287.RoughMoebius.Convolution

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage
open scoped Classical

theorem divisor_label_hyperbola {𝕂 : Type*} [AddCommMonoid 𝕂] (F : ℕ → ℕ → 𝕂) (R : ℕ) :
    (∑ r ∈ Icc 1 R, ∑ d ∈ r.divisors, F r d) =
      ∑ d ∈ Icc 1 R, ∑ t ∈ Icc 1 (R / d), F (d * t) d := by
  have he (r : ℕ) : (∑ d ∈ r.divisors, F r d) =
      ∑ p ∈ r.divisorsAntidiagonal, F (p.1 * p.2) p.1 := by
    symm
    rw [Nat.sum_divisorsAntidiagonal (fun d t ↦ F (d * t) d)]
    apply sum_congr rfl
    intro d hd
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  simp_rw [he]
  exact BombieriVinogradov.VaughanMeanValue.sum_divisorsAntidiagonal_Icc_eq_hyperbola
    (fun d t ↦ F (d * t) d) R

theorem maximalRatioError_nonneg (a b : ℕ → ℂ) (M q : ℕ) [NeZero q] :
    0 ≤ maximalRatioError a b M q :=
  (norm_nonneg _).trans (norm_ratioError_le_maximal a b M q 1)

theorem maximalRatioError_coprime_moebius_le (M A q : ℕ) [NeZero q]
    {r : ℕ} (hr : r ≠ 0) (a b : ℕ → ℂ) :
    maximalRatioError (fun n ↦ if n.Coprime (A * r) then a n else 0) b M q ≤
      ∑ d ∈ r.divisors, maximalRatioError (divisorMaskedCoefficient A d a) b M q := by
  change (⨆ ρ : (ZMod q)ˣ, ‖ratioError (Icc 1 M) (Icc 1 M)
    (fun n ↦ if n.Coprime (A * r) then a n else 0) b q ρ‖) ≤ _
  apply ciSup_le
  intro ρ
  rw [ratioError_coprime_moebius (Icc 1 M) (Icc 1 M) A hr a b q ρ]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro d hd
  have hμ : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hμ (norm_nonneg _)).trans
    (by simpa only [one_mul] using norm_ratioError_le_maximal (divisorMaskedCoefficient A d a) b M q ρ)

theorem ratioGcdFibre_small_maximal_le (A B R J M H : ℕ) (hA : 0 < A) (hB : 0 < B)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 R) (hsmall : ∀ r ∈ S, Nat.gcd (A * r) B ≤ H)
    (a b : ℕ → ℂ) :
    (∑ r ∈ S, (r.divisors.card : ℝ) ^ J / (Nat.lcm (A * r) B : ℝ) *
      maximalRatioError a b M (Nat.gcd (A * r) B)) ≤
      (((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ J *
        (1 + Real.log R) ^ (2 ^ J)) * ratioMean a b M H := by
  apply ratioGcdFibre_nonnegative_mean_le A B R J H hA hB S hS hsmall
  intro q hq
  letI : NeZero q := ⟨by have hh := (mem_Icc.mp hq).1; omega⟩
  exact maximalRatioError_nonneg a b M q

end

end Erdos287.PairPrimeMoment
