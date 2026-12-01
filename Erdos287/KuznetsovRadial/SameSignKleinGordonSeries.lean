import Erdos287.KuznetsovRadial.SameSignNativeInversion
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Nat.Choose.Sum

/-! The actual absolutely convergent double Taylor series of the Klein–Gordon cosine. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Finset.HasAntidiagonal
open scoped Topology BigOperators

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def kleinGordonCosTerm (d p s : ℂ) (q : ℕ × ℕ) : ℂ :=
  (-1 : ℂ) ^ (q.1 + q.2) * (d * s) ^ (2 * q.1) * (p * s) ^ (2 * q.2) *
    ((q.1 + q.2).factorial : ℂ) /
      ((q.1.factorial : ℂ) * (q.2.factorial : ℂ) * ((2 * (q.1 + q.2)).factorial : ℂ))

lemma norm_kleinGordonCosTerm_le (d p s : ℂ) (q : ℕ × ℕ) :
    ‖kleinGordonCosTerm d p s q‖ ≤
      ((‖d * s‖ ^ 2) ^ q.1 / (q.1.factorial : ℝ)) *
        ((‖p * s‖ ^ 2) ^ q.2 / (q.2.factorial : ℝ)) := by
  have hf : ((q.1 + q.2).factorial : ℝ) / ((2 * (q.1 + q.2)).factorial : ℝ) ≤ 1 := by
    apply (div_le_one (by positivity : 0 < ((2 * (q.1 + q.2)).factorial : ℝ))).mpr
    exact_mod_cast Nat.factorial_le (by omega : q.1 + q.2 ≤ 2 * (q.1 + q.2))
  have hn : ‖kleinGordonCosTerm d p s q‖ =
      (((‖d * s‖ ^ 2) ^ q.1 / (q.1.factorial : ℝ)) *
        ((‖p * s‖ ^ 2) ^ q.2 / (q.2.factorial : ℝ))) *
          (((q.1 + q.2).factorial : ℝ) / ((2 * (q.1 + q.2)).factorial : ℝ)) := by
    simp only [kleinGordonCosTerm, norm_div, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, Complex.norm_natCast, pow_mul, mul_pow]
    field_simp
    <;> ring
  rw [hn]
  exact mul_le_of_le_one_right (by positivity) hf

theorem summable_norm_kleinGordonCosTerm (d p s : ℂ) :
    Summable (fun q : ℕ × ℕ => ‖kleinGordonCosTerm d p s q‖) := by
  have hd := Real.summable_pow_div_factorial (‖d * s‖ ^ 2)
  have hp := Real.summable_pow_div_factorial (‖p * s‖ ^ 2)
  have hprod : Summable (fun q : ℕ × ℕ =>
      ((‖d * s‖ ^ 2) ^ q.1 / (q.1.factorial : ℝ)) *
        ((‖p * s‖ ^ 2) ^ q.2 / (q.2.factorial : ℝ))) := by
    apply (summable_prod_of_nonneg (fun q => by positivity)).mpr
    constructor
    · intro j
      change Summable (fun k : ℕ => ((‖d * s‖ ^ 2) ^ j / (j.factorial : ℝ)) *
        ((‖p * s‖ ^ 2) ^ k / (k.factorial : ℝ)))
      exact hp.mul_left _
    · simp_rw [tsum_mul_left]
      exact hd.mul_right _
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_kleinGordonCosTerm_le d p s) hprod

lemma factorial_ratio_eq_choose (j k : ℕ) :
    ((j + k).factorial : ℂ) / ((j.factorial : ℂ) * (k.factorial : ℂ)) = ((j + k).choose j : ℂ) := by
  have hh := congrArg (fun n : ℕ => (n : ℂ)) (Nat.add_choose_mul_factorial_mul_factorial k j)
  simp only [Nat.add_comm k j, Nat.cast_mul] at hh
  apply (div_eq_iff (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero j)
    (by exact_mod_cast Nat.factorial_ne_zero k))).mpr
  linear_combination -hh

lemma kleinGordonCosTerm_binomial (d p s : ℂ) (q : ℕ × ℕ) :
    kleinGordonCosTerm d p s q =
      ((-1 : ℂ) ^ (q.1 + q.2) * s ^ (2 * (q.1 + q.2)) / ((2 * (q.1 + q.2)).factorial : ℂ)) *
        (((q.1 + q.2).choose q.1 : ℂ) * ((d ^ 2) ^ q.1 * (p ^ 2) ^ q.2)) := by
  rw [← factorial_ratio_eq_choose]
  unfold kleinGordonCosTerm
  rw [mul_pow, mul_pow]
  rw [show 2 * (q.1 + q.2) = 2 * q.1 + 2 * q.2 by omega, pow_add]
  simp only [← pow_mul]
  field_simp
  <;> ring

lemma sum_antidiagonal_kleinGordonCosTerm (d p s : ℂ) (n : ℕ) :
    (∑ q ∈ antidiagonal n, kleinGordonCosTerm d p s q) =
      (-1 : ℂ) ^ n * s ^ (2 * n) * (d ^ 2 + p ^ 2) ^ n / ((2 * n).factorial : ℂ) := by
  have hbin := (Commute.all (d ^ 2) (p ^ 2)).add_pow' n
  simp only [nsmul_eq_mul] at hbin
  calc
    _ = ∑ q ∈ antidiagonal n,
        ((-1 : ℂ) ^ n * s ^ (2 * n) / ((2 * n).factorial : ℂ)) *
          ((n.choose q.1 : ℂ) * ((d ^ 2) ^ q.1 * (p ^ 2) ^ q.2)) := by
      apply Finset.sum_congr rfl
      intro q hq
      have hq' : q.1 + q.2 = n := mem_antidiagonal.mp hq
      rw [kleinGordonCosTerm_binomial, hq']
    _ = _ := by rw [← Finset.mul_sum, ← hbin]; ring

theorem tsum_antidiagonal_eq_prod {f : ℕ × ℕ → ℂ} (hf : Summable f) :
    (∑' n : ℕ, ∑ q ∈ antidiagonal n, f q) = ∑' q : ℕ × ℕ, f q := by
  have hh := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq f
  have hs := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hf
  have hsig := hs.tsum_sigma' (fun n => (hasSum_fintype _).summable)
  simp only [Function.comp_def] at hsig
  rw [hsig] at hh
  change (∑' n : ℕ, ∑' q : ↥(antidiagonal n), f q.val) = ∑' q : ℕ × ℕ, f q at hh
  calc
    _ = ∑' n : ℕ, ∑' q : ↥(antidiagonal n), f q.val := by
      apply tsum_congr
      intro n
      rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
      rfl
    _ = _ := hh

/-- The true full cosine with the physical mass sqrt(d²+p²), from its absolutely convergent double series. -/
theorem cos_sqrt_eq_tsum_kleinGordon (d p s : ℝ) :
    Complex.cos (((s * Real.sqrt (d ^ 2 + p ^ 2) : ℝ) : ℂ)) =
      ∑' q : ℕ × ℕ, kleinGordonCosTerm (d : ℂ) (p : ℂ) (s : ℂ) q := by
  rw [← tsum_antidiagonal_eq_prod (summable_norm_kleinGordonCosTerm _ _ _).of_norm]
  simp_rw [sum_antidiagonal_kleinGordonCosTerm]
  rw [Complex.cos_eq_tsum]
  apply tsum_congr
  intro n
  have he : (((s * Real.sqrt (d ^ 2 + p ^ 2) : ℝ) : ℂ)) ^ (2 * n) =
      (s : ℂ) ^ (2 * n) * ((d : ℂ) ^ 2 + (p : ℂ) ^ 2) ^ n := by
    have hroot : ((Real.sqrt (d ^ 2 + p ^ 2) : ℝ) : ℂ) ^ 2 = (d : ℂ) ^ 2 + (p : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity : 0 ≤ d ^ 2 + p ^ 2)]
      push_cast
      rfl
    rw [Complex.ofReal_mul, mul_pow]
    congr 1
    rw [pow_mul, hroot]
  rw [he]
  ring

end

end Erdos287.KuznetsovRadial
