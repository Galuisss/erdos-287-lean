import Erdos287.BesselConnection.IFundamental.PowerSeries

/-! The concrete normalized Bessel power series and its exact hypergeometric equation. -/

namespace Erdos287.BesselConnection

noncomputable section

open BesselSeries

def normalizedCoefficient (ν : ℂ) (n : ℕ) : ℂ := term 1 ν n
def normalizedSeries (ν : ℂ) : ℂ → ℂ := powerSum (normalizedCoefficient ν)
def normalizedFirst (ν : ℂ) : ℂ → ℂ := powerSum (shiftedCoefficient (normalizedCoefficient ν))
def normalizedSecond (ν : ℂ) : ℂ → ℂ := powerSum (shiftedCoefficient (shiftedCoefficient (normalizedCoefficient ν)))

lemma normalizedCoefficient_bound {ν : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (n : ℕ) :
    ‖normalizedCoefficient ν n‖ ≤ (2 : ℝ) ^ n := by
  simpa only [normalizedCoefficient, norm_one, mul_one] using norm_term_le_geometric hν 1 n

lemma normalizedFirstCoefficient_bound {ν : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (n : ℕ) :
    ‖shiftedCoefficient (normalizedCoefficient ν) n‖ ≤ 4 * (4 : ℝ) ^ n := by
  convert norm_shiftedCoefficient_le (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)
    (fun n => by simpa using normalizedCoefficient_bound hν n) n
    using 1 <;> norm_num

lemma normalizedSecondCoefficient_bound {ν : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (n : ℕ) :
    ‖shiftedCoefficient (shiftedCoefficient (normalizedCoefficient ν)) n‖ ≤ 32 * (8 : ℝ) ^ n := by
  convert norm_shiftedCoefficient_le (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 4)
    (normalizedFirstCoefficient_bound hν) n
    using 1 <;> norm_num

lemma normalizedCoefficient_step {ν : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (n : ℕ) :
    ((n : ℂ) + 1 + ν) * shiftedCoefficient (normalizedCoefficient ν) n = normalizedCoefficient ν n := by
  rw [shiftedCoefficient, normalizedCoefficient, term_succ, normalizedCoefficient]
  have hfac := factor_ne_zero hν n
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  field_simp

theorem hasDerivAt_normalizedSeries {ν w : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (hw : ‖w‖ < 1 / 8) :
    HasDerivAt (normalizedSeries ν) (normalizedFirst ν w) w := by
  apply hasDerivAt_powerSum (A := 1) (B := 2) (by norm_num) (by norm_num)
    (fun n => by simpa using normalizedCoefficient_bound hν n)
  norm_num
  exact hw

theorem hasDerivAt_normalizedFirst {ν w : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (hw : ‖w‖ < 1 / 16) :
    HasDerivAt (normalizedFirst ν) (normalizedSecond ν w) w := by
  apply hasDerivAt_powerSum (A := 4) (B := 4) (by norm_num) (by norm_num)
    (normalizedFirstCoefficient_bound hν)
  norm_num
  exact hw

lemma normalizedSeries_eq_tsum {ν : ℂ} (w : ℂ) : normalizedSeries ν w = ∑' n : ℕ, term w ν n := by
  unfold normalizedSeries powerSum
  apply tsum_congr
  intro n
  simp only [normalizedCoefficient, term, one_pow]
  ring

theorem normalized_bessel_equation {ν w : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (hw : ‖w‖ < 1 / 16) :
    w * normalizedSecond ν w + (ν + 1) * normalizedFirst ν w - normalizedSeries ν w = 0 := by
  have hs0 : Summable (fun n => normalizedCoefficient ν n * w ^ n) :=
    summable_power_terms (A := 1) (B := 2) (by norm_num) (by norm_num)
      (fun n => by simpa using normalizedCoefficient_bound hν n) (by linarith)
  have hs1 : Summable (fun n => shiftedCoefficient (normalizedCoefficient ν) n * w ^ n) :=
    summable_power_terms (A := 4) (B := 4) (by norm_num) (by norm_num)
      (normalizedFirstCoefficient_bound hν) (by linarith)
  let m : ℕ → ℂ := fun n => (n : ℂ) * shiftedCoefficient (normalizedCoefficient ν) n
  have hterm (n : ℕ) : normalizedCoefficient ν n * w ^ n -
      (ν + 1) * (shiftedCoefficient (normalizedCoefficient ν) n * w ^ n) = m n * w ^ n := by
    have hh := normalizedCoefficient_step hν n
    dsimp only [m]
    linear_combination -(w ^ n) * hh
  have hm : Summable (fun n => m n * w ^ n) :=
    (hs0.sub (hs1.mul_left (ν + 1))).congr hterm
  have hmoment : powerSum m w = w * normalizedSecond ν w := by
    rw [powerSum_eq_zero_add hm]
    have hm0 : m 0 = 0 := by simp [m]
    rw [hm0, zero_add]
    unfold normalizedSecond powerSum
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [m, shiftedCoefficient]
    ring
  have heq : normalizedSeries ν w = (ν + 1) * normalizedFirst ν w + powerSum m w := by
    calc
      _ = ∑' n : ℕ, ((ν + 1) * (shiftedCoefficient (normalizedCoefficient ν) n * w ^ n) + m n * w ^ n) := by
        apply tsum_congr
        intro n
        have hh := hterm n
        linear_combination hh
      _ = _ := by rw [(hs1.mul_left _).tsum_add hm, tsum_mul_left]; rfl
  rw [hmoment] at heq
  linear_combination -heq

end

end Erdos287.BesselConnection
