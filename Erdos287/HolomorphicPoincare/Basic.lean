module

public import Erdos287.MaassPoincare.BottomRows
public import Mathlib.NumberTheory.ModularForms.Basic

/-! Holomorphic Poincaré summands on the actual width-one cusp cosets. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Complex
open scoped MatrixGroups ModularForm

/-- The holomorphic Fourier seed, with integral nonnegative frequency. -/
def seed (n : ℕ) (z : UpperHalfPlane) : ℂ :=
  Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I) * (z : ℂ))

lemma seed_eq_maass (n : ℕ) (z : UpperHalfPlane) :
    seed n z = MaassPoincare.seed n
      (fun y => (Real.exp (-2 * Real.pi * n * y) : ℂ)) z := by
  unfold seed MaassPoincare.seed
  dsimp only
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring_nf
  simp

lemma norm_seed (n : ℕ) (z : UpperHalfPlane) :
    ‖seed n z‖ = Real.exp (-2 * Real.pi * n * z.im) := by
  rw [seed_eq_maass, MaassPoincare.norm_seed, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma norm_seed_le_one (n : ℕ) (z : UpperHalfPlane) : ‖seed n z‖ ≤ 1 := by
  rw [norm_seed, Real.exp_le_one_iff]
  have := Real.pi_pos
  have := z.im_pos
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n)) z.im_pos.le]

lemma seed_eq_of_cosetRow_eq (n : ℕ) {g h : SL(2, ℤ)}
    (he : cosetRow g = cosetRow h) (z : UpperHalfPlane) :
    seed n (g • z) = seed n (h • z) := by
  simp_rw [seed_eq_maass]
  exact MaassPoincare.seed_eq_of_cosetRow_eq n _ he z

/-- The even power of the automorphy denominator depends only on the signed primitive row. -/
lemma denom_even_pow_eq_cosetRow (w : ℕ) (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    denom g z ^ (2 * w) =
      ((cosetRow g).1 * (z : ℂ) + (cosetRow g).2) ^ (2 * w) := by
  classical
  unfold cosetRow positiveRepresentative
  split_ifs
  · rfl
  · simp only [CuspMultiplicity.modularBottomRow, Int.cast_neg]
    have he : (-(g 1 0 : ℂ) * (z : ℂ) + -(g 1 1 : ℂ)) = -denom g z := by
      change -(g 1 0 : ℂ) * (z : ℂ) + -(g 1 1 : ℂ) = -((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ))
      ring
    rw [he, Even.neg_pow (even_two_mul w)]

lemma slash_seed_eq_of_cosetRow_eq (w n : ℕ) {g h : SL(2, ℤ)}
    (he : cosetRow g = cosetRow h) :
    seed n ∣[((2 * w : ℕ) : ℤ)] g = seed n ∣[((2 * w : ℕ) : ℤ)] h := by
  funext z
  simp only [ModularForm.SL_slash_apply, zpow_neg, zpow_natCast]
  rw [seed_eq_of_cosetRow_eq n he, denom_even_pow_eq_cosetRow,
    denom_even_pow_eq_cosetRow, he]

/-- A representative independent native holomorphic slash summand of weight `2w`. -/
def term {N : ℕ} (w n : ℕ) (q : CuspCoset N) : UpperHalfPlane → ℂ :=
  Quotient.lift (fun g : CongruenceSubgroup.Gamma0 N => seed n ∣[((2 * w : ℕ) : ℤ)] g.val)
    (fun _ _ he => slash_seed_eq_of_cosetRow_eq w n he) q

@[simp] lemma term_mk {N : ℕ} (w n : ℕ) (g : CongruenceSubgroup.Gamma0 N) :
    term w n (mkCoset g) = seed n ∣[((2 * w : ℕ) : ℤ)] g.val := rfl

lemma term_slash {N : ℕ} (w n : ℕ) (a : CongruenceSubgroup.Gamma0 N)
    (q : CuspCoset N) :
    term w n q ∣[((2 * w : ℕ) : ℤ)] a.val = term w n (rightEquiv a q) := by
  induction q using Quotient.inductionOn with | h g =>
    change (seed n ∣[((2 * w : ℕ) : ℤ)] g.val) ∣[((2 * w : ℕ) : ℤ)] a.val =
      seed n ∣[((2 * w : ℕ) : ℤ)] (g.val * a.val)
    exact (SlashAction.slash_mul _ _ _ _).symm

/-- The genuine holomorphic Poincaré series for `Γ₀(N)` and the cusp infinity. -/
def series (N w n : ℕ) (z : UpperHalfPlane) : ℂ :=
  ∑' q : CuspCoset N, term w n q z

lemma series_slash_invariant {N : ℕ} (w n : ℕ) (a : CongruenceSubgroup.Gamma0 N) :
    series N w n ∣[((2 * w : ℕ) : ℤ)] a.val = series N w n := by
  funext z
  simp only [ModularForm.SL_slash_apply, series, ← tsum_mul_right]
  have hterm (q : CuspCoset N) :
      term w n q (a.val • z) * denom a.val z ^ (-(2 * w : ℕ) : ℤ) =
        term w n (rightEquiv a q) z := by
    simpa only [ModularForm.SL_slash_apply] using congrFun (term_slash w n a q) z
  simp_rw [hterm]
  exact (rightEquiv a).tsum_eq (fun q : CuspCoset N => term w n q z)

end

end Erdos287.HolomorphicPoincare
