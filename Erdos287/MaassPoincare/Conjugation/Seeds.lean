module

public import Erdos287.MaassPoincare.Conjugation.Basic
public import Erdos287.MaassPoincare.PoincareCore
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

@[expose] public section

namespace Erdos287.MaassPoincare.Conjugation

open MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

lemma contDiff_conj {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun y => conj (φ y)) :=
  Complex.conjCLE.contDiff.comp hφ

lemma conjugate_support {φ : ℝ → ℂ} {b B : ℝ}
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ∀ y, conj (φ y) ≠ 0 → b ≤ y ∧ y ≤ B := by
  intro y hy
  exact hcut y (by simpa using hy)

lemma seed_conj (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    seed (-n) (fun y => conj (φ y)) z = conj (seed n φ z) := by
  simp only [seed, map_mul, ← Complex.exp_conj, map_intCast, Int.cast_neg,
    map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]

lemma term_conj {N : ℕ} (n : ℤ) (φ : ℝ → ℂ) (q : CuspCoset N) (z : UpperHalfPlane) :
    term (-n) (fun y => conj (φ y)) q z = conj (term n φ q z) := by
  induction q using Quotient.inductionOn with | h g => exact seed_conj n φ (g.val • z)

lemma series_conj (N : ℕ) (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    series N (-n) (fun y => conj (φ y)) z = conj (series N n φ z) := by
  simp only [series, term_conj, Complex.conj_tsum]

lemma seriesOnSurface_conj (N : ℕ) (n : ℤ) (φ : ℝ → ℂ) (q : CongruenceSurface N) :
    seriesOnSurface N (-n) (fun y => conj (φ y)) q = conj (seriesOnSurface N n φ q) := by
  induction q using Quotient.inductionOn with | h z => exact series_conj N n φ z

lemma poincareL2_conj {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    poincareL2 hN (-n) (Complex.continuous_conj.comp hφ) hb (conjugate_support hcut) =
      conjugate (poincareL2 hN n hφ hb hcut) := by
  apply Lp.ext
  filter_upwards [(memLp_seriesOnSurface hN (-n) (Complex.continuous_conj.comp hφ) hb (conjugate_support hcut)).coeFn_toLp,
    conjugate_ae (poincareL2 hN n hφ hb hcut),
    (memLp_seriesOnSurface hN n hφ hb hcut).coeFn_toLp] with q hA hB hC
  exact hA.trans ((seriesOnSurface_conj N n φ q).trans (hB.trans (congrArg conj hC)).symm)

lemma iteratedDeriv_conj (k : ℕ) (φ : ℝ → ℂ) :
    iteratedDeriv k (fun y => conj (φ y)) = fun y => conj (iteratedDeriv k φ y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
    exact deriv.star'

lemma laplacianHeight_conj (n : ℤ) (φ : ℝ → ℂ) :
    laplacianHeight (-n) (fun y => conj (φ y)) = fun y => conj (laplacianHeight n φ y) := by
  funext y
  rw [laplacianHeight, iteratedDeriv_conj]
  simp only [laplacianHeight, Complex.real_smul, Int.cast_neg, mul_neg, neg_sq, map_mul,
    map_sub, Complex.conj_ofReal, map_pow, map_intCast, map_natCast, map_ofNat]

lemma laplacianSeedL2_conj {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    laplacianSeedL2 hN (-n) (contDiff_conj hφ) hb (conjugate_support hcut) =
      conjugate (laplacianSeedL2 hN n hφ hb hcut) := by
  unfold laplacianSeedL2
  rw [← poincareL2_conj]
  congr 1
  exact laplacianHeight_conj n φ

end

end Erdos287.MaassPoincare.Conjugation
