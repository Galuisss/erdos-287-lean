import Erdos287.KuznetsovRadial.SameSignNeumann
import Erdos287.HolomorphicPoincare.WeightTwoSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Absolute joint convergence of the actual odd-J Neumann arithmetic trace. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform MaassPoincare HolomorphicPoincare
open scoped Topology

set_option maxHeartbeats 1800000

def neumannMajorant {Y : ℝ} (g : LogTest Y) (R : ℝ) (n : ℕ) : ℝ :=
  (4 * derivativeBudget g * Real.exp (R ^ 2 / 3)) * (2 * R) ^ n / (n.factorial : ℝ)

lemma neumannMajorant_nonneg {Y : ℝ} (g : LogTest Y) {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    0 ≤ neumannMajorant g R n := by
  unfold neumannMajorant
  have hD := derivativeBudget_nonneg g
  positivity

lemma summable_neumannMajorant_odd {Y : ℝ} (g : LogTest Y) (R : ℝ) :
    Summable (fun k : ℕ => neumannMajorant g R (2 * k + 1)) := by
  have hh : Summable (neumannMajorant g R) := by
    change Summable (fun n : ℕ => (4 * derivativeBudget g * Real.exp (R ^ 2 / 3)) *
      (2 * R) ^ n / (n.factorial : ℝ))
    simpa only [neumannMajorant, mul_div_assoc] using
      (Real.summable_pow_div_factorial (2 * R)).mul_left
        (4 * derivativeBudget g * Real.exp (R ^ 2 / 3))
  exact hh.comp_injective (by intro a b h; change 2 * a + 1 = 2 * b + 1 at h; omega)

lemma norm_neumannTerm_div_le {Y : ℝ} (g : LogTest Y) {R c : ℝ}
    (hR : 0 ≤ R) (hc : 1 ≤ c) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖neumannTerm g n (z / (c : ℂ))‖ ≤ neumannMajorant g R n / c := by
  have hcp : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hrc : 0 ≤ R / c := div_nonneg hR hcp.le
  have hz' : ‖z / (c : ℂ)‖ ≤ R / c := by
    simpa only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcp] using
      div_le_div_of_nonneg_right hz hcp.le
  apply (norm_neumannTerm_le g hrc n hz').trans
  have he : Real.exp ((R / c) ^ 2 / 3) ≤ Real.exp (R ^ 2 / 3) := by
    gcongr
    exact div_le_self hR hc
  have hpow : c ≤ c ^ n := by simpa only [pow_one] using pow_le_pow_right₀ hc hn
  have hD := derivativeBudget_nonneg g
  calc
    _ ≤ (4 * derivativeBudget g * Real.exp (R ^ 2 / 3)) *
        ((2 * R) ^ n / c ^ n) / (n.factorial : ℝ) := by
      rw [show (2 * (R / c)) ^ n = (2 * R) ^ n / c ^ n by
        rw [show 2 * (R / c) = (2 * R) / c by ring, div_pow]]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
          (by positivity)) (by positivity)
    _ ≤ (4 * derivativeBudget g * Real.exp (R ^ 2 / 3)) *
        ((2 * R) ^ n / c) / (n.factorial : ℝ) := by
      gcongr
    _ = _ := by unfold neumannMajorant; ring

def neumannArithmeticTerm {Y : ℝ} (g : LogTest Y) {N : ℕ} (n m : ℕ)
    (k : ℕ) (q : Modulus N) : ℂ :=
  kloostermanSum q.val n m / (q.val : ℂ) *
    neumannTerm g (2 * k + 1)
      (((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℂ) / (q.val : ℂ))

lemma norm_neumannArithmeticTerm_le {Y : ℝ} (g : LogTest Y) {N : ℕ} (n m : ℕ)
    (hm : 0 < m) (k : ℕ) (q : Modulus N) :
    ‖neumannArithmeticTerm g n m k q‖ ≤
      neumannMajorant g (4 * Real.pi * Real.sqrt ((n : ℝ) * m)) (2 * k + 1) *
        ((Real.sqrt m) * (q.val.divisors.card : ℝ) *
          (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ))) := by
  have hq : (0 : ℝ) < q.val := by exact_mod_cast q.property.1
  have hq1 : (1 : ℝ) ≤ q.val := by exact_mod_cast q.property.1
  have hR : 0 ≤ 4 * Real.pi * Real.sqrt ((n : ℝ) * m) := by positivity
  have hz : ‖(((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℝ) : ℂ)‖ ≤
      4 * Real.pi * Real.sqrt ((n : ℝ) * m) := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR, le_refl]
  have hJ := norm_neumannTerm_div_le g hR hq1 (by omega : 1 ≤ 2 * k + 1) hz
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast] at hJ
  have hK := norm_kloostermanSum_le_seed q.val n m hm
  rw [neumannArithmeticTerm, norm_mul, norm_div, Complex.norm_natCast]
  apply (mul_le_mul (div_le_div_of_nonneg_right hK hq.le) hJ (norm_nonneg _) (by positivity)).trans_eq
  have he : Real.sqrt q.val / (q.val : ℝ) ^ 2 =
      (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hq]
    norm_num
  calc
    _ = neumannMajorant g (4 * Real.pi * Real.sqrt ((n : ℝ) * m)) (2 * k + 1) *
        ((Real.sqrt m) * (q.val.divisors.card : ℝ) * (Real.sqrt q.val / (q.val : ℝ) ^ 2)) := by ring
    _ = _ := by rw [he]

/-- Weil's bound makes the order and modulus sums jointly absolutely convergent, including J₁. -/
theorem summable_norm_neumannArithmeticTerm {Y : ℝ} (g : LogTest Y) {N : ℕ}
    (n m : ℕ) (hm : 0 < m) :
    Summable (fun p : ℕ × Modulus N => ‖neumannArithmeticTerm g n m p.1 p.2‖) := by
  have hs : Summable (fun q : Modulus N => (Real.sqrt m) *
      ((q.val.divisors.card : ℝ) * (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ)))) :=
    ((SinglePrimeMoment.divisor_rpow_summable
    (by norm_num : (0 : ℝ) < 1 / 2)).comp_injective
      (Subtype.val_injective (p := fun q : ℕ => 0 < q ∧ N ∣ q))).mul_left (Real.sqrt m)
  have hs' : Summable (fun q : Modulus N => (Real.sqrt m) * (q.val.divisors.card : ℝ) *
      (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ))) := by
    convert hs using 1
    funext q
    ring
  have hmajor := (summable_neumannMajorant_odd g
    (4 * Real.pi * Real.sqrt ((n : ℝ) * m))).mul_of_nonneg hs'
      (fun k => neumannMajorant_nonneg g (by positivity) _) (fun q => by positivity)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => norm_neumannArithmeticTerm_le g n m hm p.1 p.2) hmajor

theorem neumannArithmeticTerm_tsum_comm {Y : ℝ} (g : LogTest Y) {N : ℕ}
    (n m : ℕ) (hm : 0 < m) :
    (∑' k : ℕ, ∑' q : Modulus N, neumannArithmeticTerm g n m k q) =
      ∑' q : Modulus N, kloostermanSum q.val n m / (q.val : ℂ) *
        neumannProjection g (((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℂ) / (q.val : ℂ)) := by
  rw [← ((summable_norm_neumannArithmeticTerm g n m hm).of_norm).tsum_comm]
  apply tsum_congr
  intro q
  rw [neumannProjection, ← tsum_mul_left]
  rfl

end

end Erdos287.KuznetsovRadial
