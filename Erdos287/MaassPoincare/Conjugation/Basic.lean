module

public import Erdos287.MaassPoincare.SurfaceL2Lift
public import Mathlib.Analysis.CStarAlgebra.Basic

@[expose] public section

namespace Erdos287.MaassPoincare.Conjugation

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

variable {N : ℕ}

/-- Pointwise complex conjugation on the actual quotient-surface Hilbert space. -/
def conjugate (u : Lp ℂ 2 (quotientArea N)) : Lp ℂ 2 (quotientArea N) := star u

lemma conjugate_ae (u : Lp ℂ 2 (quotientArea N)) :
    conjugate u =ᵐ[quotientArea N] fun q => conj (u q) := Lp.coeFn_star u

@[simp] lemma conjugate_conjugate (u : Lp ℂ 2 (quotientArea N)) :
    conjugate (conjugate u) = u := star_star u

@[simp] lemma conjugate_zero : conjugate (0 : Lp ℂ 2 (quotientArea N)) = 0 := by
  apply Lp.ext
  filter_upwards [conjugate_ae (0 : Lp ℂ 2 (quotientArea N)), Lp.coeFn_zero ℂ 2 (quotientArea N)] with q hq hz
  simpa only [hq, hz, Pi.zero_apply, map_zero]

@[simp] lemma conjugate_add (u v : Lp ℂ 2 (quotientArea N)) :
    conjugate (u + v) = conjugate u + conjugate v := by
  apply Lp.ext
  filter_upwards [conjugate_ae (u + v), conjugate_ae u, conjugate_ae v,
    Lp.coeFn_add u v, Lp.coeFn_add (conjugate u) (conjugate v)] with q hsum hu hv hA hB
  simp only [hsum, hA, hB, Pi.add_apply, hu, hv, map_add]

@[simp] lemma conjugate_smul (c : ℂ) (u : Lp ℂ 2 (quotientArea N)) :
    conjugate (c • u) = conj c • conjugate u := by
  apply Lp.ext
  filter_upwards [conjugate_ae (c • u), conjugate_ae u, Lp.coeFn_smul c u,
    Lp.coeFn_smul (conj c) (conjugate u)] with q hA hu hB hC
  simp only [hA, hB, hC, hu, Pi.smul_apply, smul_eq_mul, map_mul]

@[simp] lemma conjugate_sub (u v : Lp ℂ 2 (quotientArea N)) :
    conjugate (u - v) = conjugate u - conjugate v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ v, conjugate_add, conjugate_smul]
  simp [sub_eq_add_neg]

lemma conjugate_inner (u v : Lp ℂ 2 (quotientArea N)) :
    inner ℂ (conjugate u) (conjugate v) = conj (inner ℂ u v) := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [conjugate_ae u, conjugate_ae v] with q hu hv
  simp only [hu, hv, RCLike.inner_apply, map_mul, Complex.conj_conj]

@[simp] lemma conjugate_norm (u : Lp ℂ 2 (quotientArea N)) : ‖conjugate u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), conjugate_inner]
  rfl

/-- The genuine conjugate-linear antiunitary of the original surface `L²`. -/
def antiunitary : Lp ℂ 2 (quotientArea N) ≃ₗᵢ⋆[ℂ] Lp ℂ 2 (quotientArea N) where
  toFun := conjugate
  invFun := conjugate
  left_inv := conjugate_conjugate
  right_inv := conjugate_conjugate
  map_add' := conjugate_add
  map_smul' := conjugate_smul
  norm_map' := conjugate_norm

@[simp] lemma antiunitary_apply (u : Lp ℂ 2 (quotientArea N)) : antiunitary u = conjugate u := rfl

lemma conjugate_inner_left (u v : Lp ℂ 2 (quotientArea N)) :
    inner ℂ (conjugate u) v = conj (inner ℂ u (conjugate v)) := by
  simpa using conjugate_inner u (conjugate v)

end

end Erdos287.MaassPoincare.Conjugation
