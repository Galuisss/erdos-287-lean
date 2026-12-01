import Erdos287.BesselSeries.Native

/-! Differentiation of the concrete normalized power series in its argument. -/

namespace Erdos287.BesselConnection

noncomputable section

open Filter Metric Set
open scoped Topology

def powerSum (c : ℕ → ℂ) (w : ℂ) : ℂ := ∑' n : ℕ, c n * w ^ n
def shiftedCoefficient (c : ℕ → ℂ) (n : ℕ) : ℂ := (n + 1 : ℕ) * c (n + 1)

lemma norm_shiftedCoefficient_le {c : ℕ → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : ∀ n, ‖c n‖ ≤ A * B ^ n) (n : ℕ) :
    ‖shiftedCoefficient c n‖ ≤ (2 * A * B) * (2 * B) ^ n := by
  have hn : (n + 1 : ℕ) ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self (n := n + 1)).le
  have hnr : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast hn
  rw [shiftedCoefficient, norm_mul, Complex.norm_natCast]
  have hh := mul_le_mul hnr (hc (n + 1)) (norm_nonneg _) (by positivity)
  convert hh using 1
  rw [pow_succ, pow_succ, mul_pow]
  ring

lemma summable_power_terms {c : ℕ → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : ∀ n, ‖c n‖ ≤ A * B ^ n) {w : ℂ} (hw : B * ‖w‖ < 1) :
    Summable (fun n => c n * w ^ n) := by
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hw).mul_left A)
  intro n
  rw [norm_mul, norm_pow, mul_pow]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (norm_nonneg w) n)

lemma powerSum_eq_zero_add {c : ℕ → ℂ} {w : ℂ} (hs : Summable (fun n => c n * w ^ n)) :
    powerSum c w = c 0 + ∑' n : ℕ, c (n + 1) * w ^ (n + 1) := by
  have h := hs.sum_add_tsum_nat_add 1
  simpa only [powerSum, Finset.sum_range_one, pow_zero, mul_one] using h.symm

theorem hasDerivAt_powerSum {c : ℕ → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hc : ∀ n, ‖c n‖ ≤ A * B ^ n) {w : ℂ} (hw : ‖w‖ < 1 / (4 * B)) :
    HasDerivAt (powerSum c) (powerSum (shiftedCoefficient c) w) w := by
  let R : ℝ := 1 / (4 * B)
  have hR : 0 < R := by dsimp [R]; positivity
  have hsum : Summable (fun n : ℕ => (2 * A * B) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  have hder (n : ℕ) (z : ℂ) :
      HasDerivAt (fun z : ℂ => c (n + 1) * z ^ (n + 1))
        (shiftedCoefficient c n * z ^ n) z := by
    convert! ((hasDerivAt_id z).pow (n + 1)).const_mul (c (n + 1)) using 1 <;>
      simp only [shiftedCoefficient, Nat.add_sub_cancel, mul_one, id_eq] <;> ring
  have hbound (n : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
      ‖shiftedCoefficient c n * z ^ n‖ ≤ (2 * A * B) * (1 / 2 : ℝ) ^ n := by
    have hzR : ‖z‖ < R := by simpa only [mem_ball, dist_zero_right] using hz
    have hbase : (2 * B) * ‖z‖ ≤ 1 / 2 := by
      have hh := (lt_div_iff₀ (show 0 < 4 * B by positivity)).mp hzR
      linarith
    rw [norm_mul, norm_pow]
    calc
      _ ≤ ((2 * A * B) * (2 * B) ^ n) * ‖z‖ ^ n :=
        mul_le_mul_of_nonneg_right (norm_shiftedCoefficient_le hA hB.le hc n) (by positivity)
      _ = (2 * A * B) * ((2 * B) * ‖z‖) ^ n := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity : 0 ≤ (2 * B) * ‖z‖) hbase _) (by positivity)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := by simpa only [mem_ball, dist_self] using hR
  have hwR : w ∈ ball (0 : ℂ) R := by simpa only [mem_ball, dist_zero_right] using hw
  have hd := hasDerivAt_tsum_of_isPreconnected hsum isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (fun n z _ => hder n z) hbound h0 (by simp : Summable (fun n : ℕ => c (n + 1) * (0 : ℂ) ^ (n + 1))) hwR
  have heq : powerSum c =ᶠ[𝓝 w] fun z => c 0 + ∑' n : ℕ, c (n + 1) * z ^ (n + 1) := by
    filter_upwards [isOpen_ball.mem_nhds hwR] with z hz
    apply powerSum_eq_zero_add
    apply summable_power_terms hA hB.le hc
    have hzR : ‖z‖ < R := by simpa only [mem_ball, dist_zero_right] using hz
    have hh := (lt_div_iff₀ (show 0 < 4 * B by positivity)).mp hzR
    linarith
  simpa only [zero_add, powerSum] using ((hasDerivAt_const w (c 0)).add hd).congr_of_eventuallyEq heq

end

end Erdos287.BesselConnection
