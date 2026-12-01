module

public import Erdos287.MaassPoincare.SurfaceL2Lift
public import Erdos287.MaassPoincare.EffectiveCusp

@[expose] public section

namespace Erdos287.MaassPoincare.Reflection

open MeasureTheory Set Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups ComplexConjugate Pointwise

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Reflection of the upper half-plane across its imaginary axis. -/
def halfPlane (z : UpperHalfPlane) : UpperHalfPlane := UpperHalfPlane.J • z

@[simp] lemma coe_halfPlane (z : UpperHalfPlane) : (halfPlane z : ℂ) = -conj (z : ℂ) :=
  UpperHalfPlane.coe_J_smul z

@[simp] lemma halfPlane_re (z : UpperHalfPlane) : (halfPlane z).re = -z.re := by
  change (halfPlane z : ℂ).re = _
  rw [coe_halfPlane]
  simp

@[simp] lemma halfPlane_im (z : UpperHalfPlane) : (halfPlane z).im = z.im := by
  change (halfPlane z : ℂ).im = _
  rw [coe_halfPlane]
  simp

@[simp] lemma halfPlane_involutive (z : UpperHalfPlane) : halfPlane (halfPlane z) = z := by
  apply UpperHalfPlane.ext
  simp

lemma halfPlane_measurePreserving : MeasurePreserving halfPlane volume volume :=
  measurePreserving_smul UpperHalfPlane.J volume

/-- Conjugation of an integral determinant-one matrix by `diag(-1,1)`. -/
def intConjugate (g : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨!![g 0 0, -g 0 1; -g 1 0, g 1 1], by
    have hg := g.property
    rw [Matrix.det_fin_two] at hg
    simpa only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, neg_mul_neg] using hg⟩

@[simp] lemma intConjugate_involutive (g : SL(2, ℤ)) : intConjugate (intConjugate g) = g := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [intConjugate]

lemma mapGL_intConjugate (g : SL(2, ℤ)) :
    mapGL ℝ (intConjugate g) = UpperHalfPlane.J * mapGL ℝ g * UpperHalfPlane.J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [intConjugate, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

lemma intConjugate_smul (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    intConjugate g • halfPlane z = halfPlane (g • z) := by
  change mapGL ℝ (intConjugate g) • (UpperHalfPlane.J • z) =
    UpperHalfPlane.J • (mapGL ℝ g • z)
  rw [mapGL_intConjugate]
  simp only [mul_smul]
  change UpperHalfPlane.J • (mapGL ℝ g • halfPlane (halfPlane z)) = _
  rw [halfPlane_involutive]

lemma intConjugate_mem_gamma0 {N : ℕ} (g : CongruenceSubgroup.Gamma0 N) :
    intConjugate g.val ∈ CongruenceSubgroup.Gamma0 N := by
  have hg : (N : ℤ) ∣ g.val 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp g.property
  change (((-g.val 1 0 : ℤ) : ZMod N)) = 0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_neg.mpr hg)

lemma exists_effective_conjugate {N : ℕ} (g : effectiveGamma0 N) :
    ∃ δ : effectiveGamma0 N, ∀ z : UpperHalfPlane, δ • halfPlane z = halfPlane (g • z) := by
  obtain ⟨γ, rfl⟩ := gammaEffectiveProjection_surjective N g
  refine ⟨gammaEffectiveProjection N ⟨intConjugate γ.val, intConjugate_mem_gamma0 γ⟩, ?_⟩
  intro z
  rw [gammaEffectiveProjection_smul, gammaEffectiveProjection_smul]
  exact intConjugate_smul γ.val z

def effectiveConjugate {N : ℕ} (g : effectiveGamma0 N) : effectiveGamma0 N :=
  (exists_effective_conjugate g).choose

lemma effectiveConjugate_smul {N : ℕ} (g : effectiveGamma0 N) (z : UpperHalfPlane) :
    effectiveConjugate g • halfPlane z = halfPlane (g • z) :=
  (exists_effective_conjugate g).choose_spec z

lemma effectiveConjugate_apply {N : ℕ} (g : effectiveGamma0 N) (z : UpperHalfPlane) :
    effectiveConjugate g • z = halfPlane (g • halfPlane z) := by
  simpa only [halfPlane_involutive] using effectiveConjugate_smul g (halfPlane z)

@[simp] lemma effectiveConjugate_involutive {N : ℕ} (g : effectiveGamma0 N) :
    effectiveConjugate (effectiveConjugate g) = g := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α := UpperHalfPlane)
  intro z
  simp only [effectiveConjugate_apply, halfPlane_involutive]

def effectiveConjugateEquiv (N : ℕ) : effectiveGamma0 N ≃ effectiveGamma0 N where
  toFun := effectiveConjugate
  invFun := effectiveConjugate
  left_inv := effectiveConjugate_involutive
  right_inv := effectiveConjugate_involutive

/-- The genuine reflection as a measurable involution. -/
def halfPlaneEquiv : UpperHalfPlane ≃ᵐ UpperHalfPlane where
  toFun := halfPlane
  invFun := halfPlane
  left_inv := halfPlane_involutive
  right_inv := halfPlane_involutive
  measurable_toFun := halfPlane_measurePreserving.measurable
  measurable_invFun := halfPlane_measurePreserving.measurable

end

end Erdos287.MaassPoincare.Reflection
