module

public import Erdos287.MaassPoincare.Reflection.Unitary
public import Erdos287.MaassPoincare.PoincareCore

@[expose] public section

namespace Erdos287.MaassPoincare.Reflection

open MeasureTheory Set Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups ComplexConjugate ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma seed_reflection (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    seed n φ (halfPlane z) = seed (-n) φ z := by
  simp only [seed, halfPlane_im, halfPlane_re, Complex.ofReal_neg, Int.cast_neg,
    mul_neg, neg_mul]

def gammaConjugate {N : ℕ} (g : CongruenceSubgroup.Gamma0 N) : CongruenceSubgroup.Gamma0 N :=
  ⟨intConjugate g.val, intConjugate_mem_gamma0 g⟩

@[simp] lemma gammaConjugate_involutive {N : ℕ} (g : CongruenceSubgroup.Gamma0 N) :
    gammaConjugate (gammaConjugate g) = g := Subtype.ext (intConjugate_involutive g.val)

lemma cosetRow_conjugate_eq {g h : SL(2, ℤ)} (he : cosetRow g = cosetRow h) :
    cosetRow (intConjugate g) = cosetRow (intConjugate h) := by
  apply (cosetRow_eq_iff _ _).mpr
  have hh := (cosetRow_eq_iff g h).mp he
  simp only [intConjugate, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination -hh

/-- The concrete involution of cusp cosets induced by geometric reflection. -/
def cuspCosetEquiv (N : ℕ) : CuspCoset N ≃ CuspCoset N where
  toFun := Quotient.map gammaConjugate (fun _ _ h => cosetRow_conjugate_eq h)
  invFun := Quotient.map gammaConjugate (fun _ _ h => cosetRow_conjugate_eq h)
  left_inv q := by
    induction q using Quotient.inductionOn with | h g =>
      change mkCoset (gammaConjugate (gammaConjugate g)) = mkCoset g
      rw [gammaConjugate_involutive]
  right_inv q := by
    induction q using Quotient.inductionOn with | h g =>
      change mkCoset (gammaConjugate (gammaConjugate g)) = mkCoset g
      rw [gammaConjugate_involutive]

lemma term_reflection {N : ℕ} (n : ℤ) (φ : ℝ → ℂ) (q : CuspCoset N) (z : UpperHalfPlane) :
    term n φ q (halfPlane z) = term (-n) φ (cuspCosetEquiv N q) z := by
  induction q using Quotient.inductionOn with | h g =>
    change seed n φ (g.val • halfPlane z) = seed (-n) φ (intConjugate g.val • z)
    have he : g.val • halfPlane z = halfPlane (intConjugate g.val • z) := by
      simpa only [intConjugate_involutive] using intConjugate_smul (intConjugate g.val) z
    rw [he, seed_reflection]

lemma series_reflection (N : ℕ) (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    series N n φ (halfPlane z) = series N (-n) φ z := by
  unfold series
  simp only [term_reflection]
  exact (cuspCosetEquiv N).tsum_eq (fun q => term (-n) φ q z)

lemma seriesOnSurface_reflection (N : ℕ) (n : ℤ) (φ : ℝ → ℂ) (q : CongruenceSurface N) :
    seriesOnSurface N n φ (surfaceEquiv N q) = seriesOnSurface N (-n) φ q := by
  induction q using Quotient.inductionOn with | h z => exact series_reflection N n φ z

/-- Geometric reflection reverses the actual Poincaré frequency and preserves its height seed. -/
lemma unitary_poincareL2 {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    unitary N (poincareL2 hN n hφ hb hcut) = poincareL2 hN (-n) hφ hb hcut := by
  apply Lp.ext
  filter_upwards [unitary_rep_ae (memLp_seriesOnSurface hN n hφ hb hcut),
    (memLp_seriesOnSurface hN (-n) hφ hb hcut).coeFn_toLp] with q hU hP
  exact hU.trans ((seriesOnSurface_reflection N n φ q).trans hP.symm)

lemma laplacianHeight_neg (n : ℤ) (φ : ℝ → ℂ) : laplacianHeight (-n) φ = laplacianHeight n φ := by
  funext y
  simp [laplacianHeight]

lemma unitary_laplacianSeedL2 {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    unitary N (laplacianSeedL2 hN n hφ hb hcut) = laplacianSeedL2 hN (-n) hφ hb hcut := by
  unfold laplacianSeedL2
  rw [unitary_poincareL2]
  congr 1
  exact (laplacianHeight_neg n φ).symm

end

end Erdos287.MaassPoincare.Reflection
