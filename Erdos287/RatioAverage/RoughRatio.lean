import Erdos287.RatioAverage.RoughConvolution

/-! B2 for actual finite convolutions of at most eight rough interval factors. -/

namespace Erdos287.RatioAverage

open scoped Classical

/-- B2 with the concrete rough convolution, original unit restrictions and actual class maximum. -/
theorem RoughBox.ratioMean_bound {k : ℕ} (B : RoughBox k) (hk : k ≤ 7)
    (a : ℕ → ℂ) {v V T : ℝ} (hv : 1000000000000000000000000 ≤ v)
    (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (hT : 1 ≤ T) (t : Fin k → ℝ) (ht : ∀ i, 1 ≤ t i) (hmax : ∀ i, t i ≤ T)
    (hL0 : T ≤ (B.frontLower : ℝ)) (hU0 : (B.frontUpper : ℝ) ≤ 2 * T)
    (hL : ∀ i, t i ≤ B.tailLower i) (hU : ∀ i, (B.tailUpper i : ℝ) ≤ 2 * t i)
    (hprod : T * ∏ i, t i ≤ 2 * V) (hbox : V ≤ (2 : ℝ) ^ (k + 1) * T * ∏ i, t i)
    (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (ha : ∀ n ∈ Finset.Icc 1 ⌊2 * V⌋₊, ‖a n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (A Z : ℕ) :
    ratioMean a (B.coefficient (Real.exp (v ^ (1 / 4 : ℝ))) A Z) ⌊2 * V⌋₊ H ≤
      V ^ 2 * Real.exp (-Real.sqrt v / 2) := by
  have hv0 : 0 ≤ v := by linarith
  have hV1 : 1 ≤ V := (Real.one_le_exp (by linarith : 0 ≤ v / 15)).trans hVlower
  have hTpos : 0 < T := by linarith
  have hprod1 : 1 ≤ ∏ i, t i := Finset.one_le_prod₀ (fun i _ => ht i)
  have hTV : T ≤ 2 * V := (le_mul_of_one_le_right hTpos.le hprod1).trans hprod
  have htwoT : 2 * T ≤ Real.exp v := (by linarith : 2 * T ≤ 4 * V).trans
    (four_mul_support_le_exp (by linarith) hVupper)
  have hfront1 : 1 ≤ B.frontLower := by exact_mod_cast hT.trans hL0
  have htail1 (i : Fin k) : 1 ≤ B.tailLower i := by exact_mod_cast (ht i).trans (hL i)
  have hfrontlog : Real.log B.frontUpper ≤ v := by
    by_cases hzero : B.frontUpper = 0
    · simpa only [hzero, Nat.cast_zero, Real.log_zero] using hv0
    · have hh := Real.log_le_log (show (0 : ℝ) < B.frontUpper by exact_mod_cast (show 0 < B.frontUpper by omega))
        (hU0.trans htwoT)
      simpa only [Real.log_exp] using hh
  have htaillog (i : Fin k) : Real.log (B.tailUpper i) ≤ v := by
    by_cases hzero : B.tailUpper i = 0
    · simpa only [hzero, Nat.cast_zero, Real.log_zero] using hv0
    · have hh := Real.log_le_log (show (0 : ℝ) < B.tailUpper i by exact_mod_cast (show 0 < B.tailUpper i by omega))
        ((hU i).trans ((mul_le_mul_of_nonneg_left (hmax i) (by norm_num)).trans htwoT))
      simpa only [Real.log_exp] using hh
  apply ratioMean_bound_of_b3 a (B.coefficient (Real.exp (v ^ (1 / 4 : ℝ))) A Z)
    hv hV1 hVupper H hH ha
  · intro n hn
    exact B.norm_coefficient_le hk hv0 hfront1 htail1 hfrontlog htaillog A Z n
      (by have := (Finset.mem_Icc.mp hn).1; omega)
  · intro r _hr hr χ hχ d hd
    exact B.characterSum_b3 hk hv hVlower hVupper hT t ht hmax hL0 hU0 hL hU hprod hbox
      χ hχ hr d hd A Z ⌊2 * V⌋₊

end Erdos287.RatioAverage
