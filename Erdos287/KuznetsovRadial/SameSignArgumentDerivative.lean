import Erdos287.KuznetsovRadial.SameSignNeumannKernel
import Erdos287.HolomorphicPoincare.NativeBessel
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Native J argument derivatives from the genuinely convergent factorial power series. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open Set Filter HolomorphicPoincare
open scoped Topology

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def natBesselSeriesTerm (n j : ℕ) (z : ℂ) : ℂ :=
  z ^ j / ((j.factorial : ℂ) * ((n + j).factorial : ℂ))

lemma norm_natBesselSeriesTerm_le (n j : ℕ) {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖natBesselSeriesTerm n j z‖ ≤ R ^ j / (j.factorial : ℝ) := by
  have hn : (1 : ℝ) ≤ (n + j).factorial := by
    exact_mod_cast (show 1 ≤ (n + j).factorial by have hh := Nat.factorial_pos (n + j); omega)
  rw [natBesselSeriesTerm, norm_div, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg z) hz j) (by positivity)
  nlinarith [show (0 : ℝ) ≤ j.factorial by positivity]

lemma hasDerivAt_natBesselSeriesTerm (n j : ℕ) (z : ℂ) :
    HasDerivAt (natBesselSeriesTerm n j)
      (((j : ℂ) * z ^ (j - 1)) / ((j.factorial : ℂ) * ((n + j).factorial : ℂ))) z := by
  unfold natBesselSeriesTerm
  convert! ((hasDerivAt_id z).pow j).div_const
    ((j.factorial : ℂ) * ((n + j).factorial : ℂ)) using 1
  simp only [id_eq, mul_one]

lemma deriv_natBesselSeriesTerm_zero (n : ℕ) (z : ℂ) :
    deriv (natBesselSeriesTerm n 0) z = 0 := by
  rw [(hasDerivAt_natBesselSeriesTerm n 0 z).deriv]
  simp

lemma deriv_natBesselSeriesTerm_succ (n j : ℕ) (z : ℂ) :
    deriv (natBesselSeriesTerm n (j + 1)) z = natBesselSeriesTerm (n + 1) j z := by
  have hj : (j + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hnf : ((n + j + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [(hasDerivAt_natBesselSeriesTerm n (j + 1) z).deriv]
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    natBesselSeriesTerm]
  rw [show n + 1 + j = n + (j + 1) by omega]
  field_simp
  <;> ring

/-- The actual native factorial series has the shifted native series as its derivative. -/
theorem hasDerivAt_besselSeries (n : ℕ) (z : ℂ) :
    HasDerivAt (besselSeries n) (besselSeries (n + 1) z) z := by
  let U : Set ℂ := Metric.ball 0 (‖z‖ + 1)
  let b : ℕ → ℝ := fun j => (‖z‖ + 1) ^ j / (j.factorial : ℝ)
  have hb : Summable b := Real.summable_pow_div_factorial _
  have hF : ∀ j : ℕ, DifferentiableOn ℂ (natBesselSeriesTerm n j) U := by
    intro j w _
    exact (hasDerivAt_natBesselSeriesTerm n j w).differentiableAt.differentiableWithinAt
  have hbound : ∀ j : ℕ, ∀ w : ℂ, w ∈ U → ‖natBesselSeriesTerm n j w‖ ≤ b j := by
    intro j w hw
    apply norm_natBesselSeriesTerm_le n j (by positivity)
    exact (by simpa only [U, Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < ‖z‖ + 1).le
  have hz : z ∈ U := by simp [U]
  have hdiff := (Complex.differentiableOn_tsum_of_summable_norm hb hF Metric.isOpen_ball hbound).differentiableAt
    (Metric.isOpen_ball.mem_nhds hz)
  have hd := Complex.hasSum_deriv_of_summable_norm hb hF Metric.isOpen_ball hbound hz
  have he : (fun w : ℂ => ∑' j : ℕ, natBesselSeriesTerm n j w) = besselSeries n := rfl
  rw [he] at hd hdiff
  apply hdiff.hasDerivAt.congr_deriv
  have hsum := (hd.summable.sum_add_tsum_nat_add 1).symm
  simp only [Finset.sum_range_one, deriv_natBesselSeriesTerm_zero, zero_add,
    deriv_natBesselSeriesTerm_succ] at hsum
  exact hd.tsum_eq.symm.trans hsum

lemma nativeJNat_eq_series (n : ℕ) (z : ℂ) :
    nativeJNat n z = (z / 2) ^ n * besselSeries n (-(z / 2) ^ 2) := by
  have hh := besselJ_nat_eq_series n (z / 2)
  simpa only [nativeJNat, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)] using hh

lemma besselSeries_contiguous (n : ℕ) (z : ℂ) :
    besselSeries n z = (n + 1 : ℂ) * besselSeries (n + 1) z + z * besselSeries (n + 2) z := by
  have hh := regularized01_contiguous ((n : ℂ) + 1) z
  rw [regularizedHGFun_nat_eq_besselSeries] at hh
  have h₁ : (n : ℂ) + 1 + 1 = ((n + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
  have h₂ : (n : ℂ) + 1 + 2 = ((n + 2 : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [h₁, h₂, regularizedHGFun_nat_eq_besselSeries, regularizedHGFun_nat_eq_besselSeries] at hh
  exact hh

/-- The zero-order native J derivative holds on the entire argument plane. -/
theorem hasDerivAt_nativeJNat_zero (z : ℂ) :
    HasDerivAt (nativeJNat 0) (-nativeJNat 1 z) z := by
  have ha : HasDerivAt (fun w : ℂ => -(w / 2) ^ 2) (-z / 2) z := by
    have hh := (((hasDerivAt_id z).div_const 2).pow 2).neg
    simp only [Pi.pow_apply, id_eq, pow_one, Nat.cast_ofNat] at hh
    convert hh using 1 <;> ring
  have hh := (hasDerivAt_besselSeries 0 (-(z / 2) ^ 2)).comp z ha
  have he : nativeJNat 0 = fun w : ℂ => besselSeries 0 (-(w / 2) ^ 2) := by
    funext w
    simp only [nativeJNat_eq_series, pow_zero, one_mul]
  rw [he]
  simp only [Function.comp_def] at hh
  apply hh.congr_deriv
  rw [nativeJNat_eq_series]
  simp only [pow_one]
  ring

/-- The first native J radial primitive, without a singular quotient at zero. -/
theorem hasDerivAt_mul_nativeJNat_one (z : ℂ) :
    HasDerivAt (fun w : ℂ => w * nativeJNat 1 w) (z * nativeJNat 0 z) z := by
  have ha : HasDerivAt (fun w : ℂ => -(w / 2) ^ 2) (-z / 2) z := by
    have hh := (((hasDerivAt_id z).div_const 2).pow 2).neg
    simp only [Pi.pow_apply, id_eq, pow_one, Nat.cast_ofNat] at hh
    convert hh using 1 <;> ring
  have hh := ((hasDerivAt_id z).mul
    (((hasDerivAt_id z).div_const 2).mul ((hasDerivAt_besselSeries 1 (-(z / 2) ^ 2)).comp z ha)))
  have he : (fun w : ℂ => w * nativeJNat 1 w) =
      fun w : ℂ => w * ((w / 2) * besselSeries 1 (-(w / 2) ^ 2)) := by
    funext w
    simp only [nativeJNat_eq_series, pow_one]
  rw [he]
  simp only [Function.comp_def, Pi.mul_apply, id_eq] at hh
  apply hh.congr_deriv
  rw [nativeJNat_eq_series, pow_zero, one_mul, besselSeries_contiguous 0]
  norm_num only [Nat.cast_zero, zero_add, one_mul]
  ring

end

end Erdos287.KuznetsovRadial
