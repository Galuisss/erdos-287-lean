module

public import Erdos287.HolomorphicSieve.Parseval
public import Erdos287.HolomorphicSieve.GammaTail
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The actual q-coefficient bound from hyperbolic cusp packing and Gamma tails. -/

@[expose] public section

namespace Erdos287.HolomorphicSieve

noncomputable section

open MeasureTheory Set MaassPoincare

def coefficientMass {N m : ℕ} (f : Forms N (m + 2)) (I : Finset ℕ) : ℝ :=
  ∑ n ∈ I, ‖qCoefficient f n‖ ^ 2 / (4 * Real.pi * n) ^ (m + 1)

lemma coefficientMass_nonneg {N m : ℕ} (f : Forms N (m + 2)) (I : Finset ℕ) :
    0 ≤ coefficientMass f I := by unfold coefficientMass; positivity

lemma coefficientMass_gamma_bound {N m : ℕ} [NeZero N] (hN : 0 < N)
    (f : Forms N (m + 2)) (I : Finset ℕ) (hn : ∀ n ∈ I, 0 < n)
    {b : ℝ} (hb : 0 < b) (hab : ∀ n ∈ I, (4 * Real.pi * n) * b ≤ 1) :
    Real.exp (-1) * m.factorial * coefficientMass f I ≤
      (1 + Real.pi / ((N : ℝ) * b)) * ‖peterssonVector f‖ ^ 2 := by
  have hpos (n : ℕ) (hnI : n ∈ I) : 0 < (4 * Real.pi * n : ℝ) :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (by exact_mod_cast hn n hnI)
  have hint (n : ℕ) (hnI : n ∈ I) :
      IntegrableOn (fun y : ℝ => ‖qCoefficient f n‖ ^ 2 *
        (y ^ m * Real.exp (-(4 * Real.pi * n * y)))) (Ici b) :=
    (scaled_powerExp_integrable m (hpos n hnI) hb).const_mul _
  have hmass := weighted_highStrip_integrable_and_bound hN f hb
  have hheight := heightDensity_integrable_and_integral hb hmass.1
  calc
    _ = ∑ n ∈ I, ‖qCoefficient f n‖ ^ 2 *
        (Real.exp (-1) * m.factorial / (4 * Real.pi * n) ^ (m + 1)) := by
      unfold coefficientMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hnI
      ring
    _ ≤ ∑ n ∈ I, ∫ y in Ici b, ‖qCoefficient f n‖ ^ 2 *
        (y ^ m * Real.exp (-(4 * Real.pi * n * y))) := by
      apply Finset.sum_le_sum
      intro n hnI
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (scaled_powerExp_tail_lower m (hpos n hnI) hb (hab n hnI)) (sq_nonneg _)
    _ = ∫ y in Ici b, ∑ n ∈ I, ‖qCoefficient f n‖ ^ 2 *
        (y ^ m * Real.exp (-(4 * Real.pi * n * y))) := (integral_finsetSum I hint).symm
    _ ≤ ∫ y in Ici b, heightDensity (weighted (m + 2) f) y := by
      apply integral_mono_ae (integrable_finsetSum I hint) hheight.1
      filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
      exact finite_qCoefficient_height_le f I (hb.trans_le hy)
    _ = ∫ z in highStrip b, ‖weighted (m + 2) f z‖ ^ 2 := hheight.2
    _ ≤ _ := hmass.2

lemma coefficientMass_fixed_bound {N m : ℕ} [NeZero N] (hN : 0 < N)
    (f : Forms N (m + 2)) (I : Finset ℕ) {P : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    (m.factorial : ℝ) * coefficientMass f I ≤
      400 * (1 + P / N) * ‖peterssonVector f‖ ^ 2 := by
  let b : ℝ := 1 / (8 * Real.pi * P)
  have hb : 0 < b := by dsimp only [b]; positivity
  have hab (n : ℕ) (hnI : n ∈ I) : (4 * Real.pi * n) * b ≤ 1 := by
    dsimp only [b]
    rw [mul_one_div, div_le_one (by positivity)]
    nlinarith [Real.pi_pos, hnP n hnI]
  have hh := coefficientMass_gamma_bound hN f I hn hb hab
  have he : Real.exp (1 : ℝ) * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
  have hx := mul_le_mul_of_nonneg_left hh (Real.exp_pos 1).le
  simp only [← mul_assoc] at hx
  rw [he, one_mul] at hx
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hgeom : 1 + Real.pi / ((N : ℝ) * b) ≤ 129 * (1 + P / N) := by
    have heq : Real.pi / ((N : ℝ) * b) = 8 * Real.pi ^ 2 * (P / N) := by
      dsimp only [b]
      field_simp
    rw [heq]
    have hp : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
    have hq : 0 ≤ P / N := div_nonneg hP.le hNreal.le
    nlinarith
  calc
    _ ≤ Real.exp 1 * ((1 + Real.pi / ((N : ℝ) * b)) * ‖peterssonVector f‖ ^ 2) := by simpa only [mul_assoc] using hx
    _ ≤ Real.exp 1 * (129 * (1 + P / N) * ‖peterssonVector f‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom (sq_nonneg _)) (Real.exp_pos 1).le
    _ ≤ _ := by
      have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      have hq : 0 ≤ (1 + P / N) * ‖peterssonVector f‖ ^ 2 := by positivity
      nlinarith

end

end Erdos287.HolomorphicSieve
