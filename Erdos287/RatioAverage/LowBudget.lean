import Erdos287.RatioAverage.HighBudget
import Erdos287.RatioAverage.LowConductors

/-! The explicit small-conductor B3 budget in the B2 ratio average. -/

namespace Erdos287.RatioAverage

open scoped Classical

noncomputable def b3Decay (v : ℝ) : ℝ :=
  Real.exp (-v / 30000000) + Real.exp (-(v ^ (3 / 4 : ℝ)) / 300)

theorem b3Decay_nonneg (v : ℝ) : 0 ≤ b3Decay v := by unfold b3Decay; positivity

theorem b3Decay_mul_exp_le {v : ℝ} (hv : 1000000000000000000000000 ≤ v) :
    Real.exp (Real.sqrt v) * b3Decay v ≤ 2 * Real.exp (-2 * Real.sqrt v) := by
  have hv0 : 0 ≤ v := by linarith
  have hs0 := Real.sqrt_nonneg v
  have hs : (1000000000000 : ℝ) ≤ Real.sqrt v := by
    have hh := Real.sqrt_le_sqrt hv
    norm_num at hh
    exact hh
  have ht : (1000000 : ℝ) ≤ v ^ (1 / 4 : ℝ) := by
    rw [one_div]
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num : (0 : ℝ) ≤ 1000000) hv0
      (by norm_num : (0 : ℝ) < 4)).mpr
    norm_num [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    exact hv
  have hvlarge : 3 * Real.sqrt v ≤ v / 30000000 := by
    nlinarith [Real.sq_sqrt hv0, mul_nonneg hs0 (sub_nonneg.mpr hs)]
  have hthreequarter : v ^ (3 / 4 : ℝ) = Real.sqrt v * v ^ (1 / 4 : ℝ) := by
    rw [show (3 / 4 : ℝ) = 1 / 2 + 1 / 4 by norm_num,
      Real.rpow_add (by linarith : 0 < v), ← Real.sqrt_eq_rpow]
  have hvquarter : 3 * Real.sqrt v ≤ v ^ (3 / 4 : ℝ) / 300 := by
    rw [hthreequarter]
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr ht)]
  have he1 : Real.exp (-v / 30000000) ≤ Real.exp (-3 * Real.sqrt v) :=
    Real.exp_le_exp.mpr (by linarith only [hvlarge])
  have he2 : Real.exp (-(v ^ (3 / 4 : ℝ)) / 300) ≤ Real.exp (-3 * Real.sqrt v) :=
    Real.exp_le_exp.mpr (by linarith only [hvquarter])
  have hdecay : b3Decay v ≤ 2 * Real.exp (-3 * Real.sqrt v) := by
    unfold b3Decay
    linarith only [he1, he2]
  calc
    _ ≤ Real.exp (Real.sqrt v) * (2 * Real.exp (-3 * Real.sqrt v)) :=
      mul_le_mul_of_nonneg_left hdecay (Real.exp_pos _).le
    _ = 2 * (Real.exp (Real.sqrt v) * Real.exp (-3 * Real.sqrt v)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 1; congr 1; ring

theorem low_polynomial_exponential_payment {v : ℝ}
    (hv : 1000000000000000000000000 ≤ v) :
    2000000000000000 * (2 + v) ^ 312 * Real.exp (Real.sqrt v) * b3Decay v ≤
      (1 / 2 : ℝ) * Real.exp (-Real.sqrt v / 2) := by
  have hv0 : 0 ≤ v := by linarith
  have hL : 2 ≤ 2 + v := by linarith
  have hgap : (4000000000000000 : ℝ) ≤ 100 * (2 + v) ^ 65692 := by
    calc
      (4000000000000000 : ℝ) ≤ 100 * 2 ^ 46 := by norm_num
      _ ≤ 100 * (2 + v) ^ 46 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL 46) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith only [hv0] : 1 ≤ 2 + v) (by norm_num : 46 ≤ 65692)) (by norm_num)
  have hcoeff : 4000000000000000 * (2 + v) ^ 312 ≤ 100 * (2 + v) ^ 66004 := by
    rw [show 66004 = 312 + 65692 from rfl, pow_add]
    have hh := mul_le_mul_of_nonneg_right hgap (by positivity : 0 ≤ (2 + v) ^ 312)
    rw [mul_assoc, mul_comm ((2 + v) ^ 65692) ((2 + v) ^ 312)] at hh
    exact hh
  have hexp : Real.exp (-2 * Real.sqrt v) ≤ Real.exp (-Real.sqrt v) :=
    Real.exp_le_exp.mpr (by linarith only [Real.sqrt_nonneg v])
  calc
    _ = (2000000000000000 * (2 + v) ^ 312) * (Real.exp (Real.sqrt v) * b3Decay v) := by
      generalize (2 + v) = L
      ring
    _ ≤ (2000000000000000 * (2 + v) ^ 312) * (2 * Real.exp (-2 * Real.sqrt v)) :=
      mul_le_mul_of_nonneg_left (b3Decay_mul_exp_le hv) (by positivity)
    _ = (4000000000000000 * (2 + v) ^ 312) * Real.exp (-2 * Real.sqrt v) := by
      generalize (2 + v) = L
      ring
    _ ≤ (100 * (2 + v) ^ 66004) * Real.exp (-Real.sqrt v) :=
      mul_le_mul hcoeff hexp (Real.exp_pos _).le (by positivity)
    _ ≤ _ := high_polynomial_exponential_payment hv

/-- The actual low-conductor ratio mean consumes half the B2 budget once B3 is supplied. -/
theorem lowConductorRatioMean_half_budget_of_b3 (a b : ℕ → ℂ) {v V : ℝ}
    (hv : 1000000000000000000000000 ≤ v) (hV : 1 ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (ha : ∀ n ∈ Finset.Icc 1 ⌊2 * V⌋₊, ‖a n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (hsmall : ∀ (r : ℕ) [NeZero r], r ≤ ⌊Real.exp (Real.sqrt v)⌋₊ →
      ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 → ∀ d : ℕ, 1 ≤ d →
        ‖characterSum (Finset.Icc 1 ⌊2 * V⌋₊) (fun n => if Nat.Coprime n d then b n else 0) χ‖ ≤
          (1000000000000000 * V * (2 + v) ^ 40 * b3Decay v) * (d.divisors.card : ℝ) ^ 2) :
    lowConductorRatioMean a b ⌊2 * V⌋₊ ⌊Real.exp (Real.sqrt v)⌋₊ H ≤
      V ^ 2 / 2 * Real.exp (-Real.sqrt v / 2) := by
  have hv0 : 0 ≤ v := by linarith
  have hV0 : 0 ≤ V := by linarith
  let M := ⌊2 * V⌋₊
  let R := ⌊Real.exp (Real.sqrt v)⌋₊
  by_cases hH0 : H = 0
  · subst H
    simp only [lowConductorRatioMean, Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty]
    positivity
  have hH1 : 1 ≤ H := by omega
  have hM1 : 1 ≤ M := Nat.le_floor (by norm_num only [Nat.cast_one]; linarith only [hV])
  have hM : (M : ℝ) ≤ 2 * V := Nat.floor_le (by linarith)
  have hHV : (H : ℝ) ≤ V := hH.trans (mul_le_of_le_one_right hV0
    (Real.exp_le_one_iff.mpr (by linarith [Real.sqrt_nonneg v])))
  have hlogH : Real.log H ≤ v := by
    have hh := Real.log_le_log (show (0 : ℝ) < H by exact_mod_cast hH1)
      (hHV.trans ((by linarith : V ≤ 2 * V).trans (two_mul_support_le_exp (by linarith) hVupper)))
    simpa only [Real.log_exp] using hh
  have hlogH0 := Real.log_nonneg (show (1 : ℝ) ≤ H by exact_mod_cast hH1)
  have hlogM : Real.log M ≤ v := by
    have hh := Real.log_le_log (show (0 : ℝ) < M by exact_mod_cast hM1)
      (hM.trans (two_mul_support_le_exp (by linarith) hVupper))
    simpa only [Real.log_exp] using hh
  have hR : (R : ℝ) ≤ Real.exp (Real.sqrt v) := Nat.floor_le (Real.exp_pos _).le
  have hA : coefficientL1 a M ≤ 2 * V * (2 + v) ^ 264 :=
    (coefficientL1_divisor_bound a M hv0 hlogM ha).trans (mul_le_mul_of_nonneg_right hM (by positivity))
  have hB : 0 ≤ 1000000000000000 * V * (2 + v) ^ 40 * b3Decay v := by
    exact mul_nonneg (by positivity) (b3Decay_nonneg v)
  have hraw := lowConductorRatioMean_le a b M R H hB hsmall
  have hbound : lowConductorRatioMean a b M R H ≤
      V ^ 2 * (2000000000000000 * (2 + v) ^ 312 * Real.exp (Real.sqrt v) * b3Decay v) := by
    calc
      _ ≤ (R : ℝ) * coefficientL1 a M *
          (1000000000000000 * V * (2 + v) ^ 40 * b3Decay v) * (1 + Real.log H) ^ 8 := hraw
      _ ≤ Real.exp (Real.sqrt v) * (2 * V * (2 + v) ^ 264) *
          (1000000000000000 * V * (2 + v) ^ 40 * b3Decay v) * (2 + v) ^ 8 := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul hR hA (coefficientL1_nonneg a M) (Real.exp_pos _).le) hB
        · exact pow_le_pow_left₀ (by linarith only [hlogH0]) (by linarith only [hlogH]) 8
        · positivity
        · exact mul_nonneg (by positivity) hB
      _ = _ := by generalize (2 + v) = L; ring
  apply hbound.trans
  have hh := mul_le_mul_of_nonneg_left (low_polynomial_exponential_payment hv) (sq_nonneg V)
  generalize (2 + v) = L at hh ⊢
  nlinarith only [hh]

theorem ratioMean_bound_of_b3 (a b : ℕ → ℂ) {v V : ℝ}
    (hv : 1000000000000000000000000 ≤ v) (hV : 1 ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (ha : ∀ n ∈ Finset.Icc 1 ⌊2 * V⌋₊, ‖a n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (hb : ∀ n ∈ Finset.Icc 1 ⌊2 * V⌋₊, ‖b n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (hsmall : ∀ (r : ℕ) [NeZero r], r ≤ ⌊Real.exp (Real.sqrt v)⌋₊ →
      ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 → ∀ d : ℕ, 1 ≤ d →
        ‖characterSum (Finset.Icc 1 ⌊2 * V⌋₊) (fun n => if Nat.Coprime n d then b n else 0) χ‖ ≤
          (1000000000000000 * V * (2 + v) ^ 40 * b3Decay v) * (d.divisors.card : ℝ) ^ 2) :
    ratioMean a b ⌊2 * V⌋₊ H ≤ V ^ 2 * Real.exp (-Real.sqrt v / 2) := by
  have hsplit := ratioMean_le_conductor_split a b ⌊2 * V⌋₊ ⌊Real.exp (Real.sqrt v)⌋₊ H
  have hlo := lowConductorRatioMean_half_budget_of_b3 a b hv hV hVupper H hH ha hsmall
  have hhi := highConductorRatioMean_half_budget a b hv hV hVupper H hH ha hb
  linarith only [hsplit, hlo, hhi]

end Erdos287.RatioAverage
