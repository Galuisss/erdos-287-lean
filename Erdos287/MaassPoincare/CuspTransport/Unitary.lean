module

public import Erdos287.MaassPoincare.CuspTransport.Quotient
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section

namespace Erdos287.MaassPoincare.CuspTransport

open MeasureTheory Set CuspNormalizer

noncomputable section

variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u)

lemma surfaceEquiv_symm_measurePreserving : MeasurePreserving (surfaceEquiv w hu).symm
    (quotientArea (u * v)) (quotientArea (u * v)) :=
  MeasurePreserving.symm _ (surfaceEquiv_measurePreserving w hu)

/-- Pullback by the actual Atkin–Lehner surface automorphism is a genuine complex `L²` unitary. -/
def unitary : Lp ℂ 2 (quotientArea (u * v)) ≃ₗᵢ[ℂ] Lp ℂ 2 (quotientArea (u * v)) where
  toLinearMap := Lp.compMeasurePreservingₗ ℂ (surfaceEquiv w hu) (surfaceEquiv_measurePreserving w hu)
  invFun := Lp.compMeasurePreserving (surfaceEquiv w hu).symm (surfaceEquiv_symm_measurePreserving w hu)
  left_inv f := by
    change Lp.compMeasurePreserving (surfaceEquiv w hu).symm _
      (Lp.compMeasurePreserving (surfaceEquiv w hu) _ f) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    have he : (surfaceEquiv w hu) ∘ (surfaceEquiv w hu).symm = id :=
      funext (surfaceEquiv w hu).apply_symm_apply
    simp only [he, Lp.compMeasurePreserving_id_apply]
  right_inv f := by
    change Lp.compMeasurePreserving (surfaceEquiv w hu) _
      (Lp.compMeasurePreserving (surfaceEquiv w hu).symm _ f) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    have he : (surfaceEquiv w hu).symm ∘ (surfaceEquiv w hu) = id :=
      funext (surfaceEquiv w hu).symm_apply_apply
    simp only [he, Lp.compMeasurePreserving_id_apply]
  norm_map' := fun f => Lp.norm_compMeasurePreserving f (surfaceEquiv_measurePreserving w hu)

lemma unitary_apply_def (f : Lp ℂ 2 (quotientArea (u * v))) :
    unitary w hu f = Lp.compMeasurePreserving (surfaceEquiv w hu)
      (surfaceEquiv_measurePreserving w hu) f := rfl

lemma unitary_symm_apply_def (f : Lp ℂ 2 (quotientArea (u * v))) :
    (unitary w hu).symm f = Lp.compMeasurePreserving (surfaceEquiv w hu).symm
      (surfaceEquiv_symm_measurePreserving w hu) f := rfl

lemma unitary_coe_ae (f : Lp ℂ 2 (quotientArea (u * v))) :
    unitary w hu f =ᵐ[quotientArea (u * v)] f ∘ surfaceEquiv w hu :=
  Lp.coeFn_compMeasurePreserving f (surfaceEquiv_measurePreserving w hu)

@[simp] lemma unitary_norm (f : Lp ℂ 2 (quotientArea (u * v))) : ‖unitary w hu f‖ = ‖f‖ :=
  (unitary w hu).norm_map f

@[simp] lemma unitary_inner (f g : Lp ℂ 2 (quotientArea (u * v))) :
    inner ℂ (unitary w hu f) (unitary w hu g) = inner ℂ f g :=
  (unitary w hu).inner_map_map f g

lemma unitary_inner_left (f g : Lp ℂ 2 (quotientArea (u * v))) :
    inner ℂ (unitary w hu f) g = inner ℂ f ((unitary w hu).symm g) :=
  (unitary w hu).inner_map_eq_flip f g

/-- Every actual `L²` representative transports by the concrete normalized matrix action. -/
lemma unitary_rep_ae {F : CongruenceSurface (u * v) → ℂ}
    (hF : MemLp F 2 (quotientArea (u * v))) :
    unitary w hu (hF.toLp F) =ᵐ[quotientArea (u * v)] F ∘ surfaceEquiv w hu := by
  filter_upwards [unitary_coe_ae w hu (hF.toLp F),
    (surfaceEquiv_measurePreserving w hu).quasiMeasurePreserving.ae hF.coeFn_toLp] with q hq hrep
  exact hq.trans hrep

/-- The actual Poincaré vector based at the normalized cusp, as a transported genuine vector. -/
def cuspPoincareL2 (hv : 0 < v) (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    Lp ℂ 2 (quotientArea (u * v)) :=
  (unitary w hu).symm (poincareL2 (Nat.mul_pos hu hv) n hφ hb hcut)

lemma cuspPoincareL2_coe_ae (hv : 0 < v) (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    cuspPoincareL2 w hu hv n hφ hb hcut =ᵐ[quotientArea (u * v)]
      seriesOnSurface (u * v) n φ ∘ (surfaceEquiv w hu).symm := by
  filter_upwards [Lp.coeFn_compMeasurePreserving
    (poincareL2 (Nat.mul_pos hu hv) n hφ hb hcut) (surfaceEquiv_symm_measurePreserving w hu),
    (surfaceEquiv_symm_measurePreserving w hu).quasiMeasurePreserving.ae
      (memLp_seriesOnSurface (Nat.mul_pos hu hv) n hφ hb hcut).coeFn_toLp] with q hq hrep
  exact hq.trans hrep

@[simp] lemma cuspPoincareL2_norm (hv : 0 < v) (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ‖cuspPoincareL2 w hu hv n hφ hb hcut‖ = ‖poincareL2 (Nat.mul_pos hu hv) n hφ hb hcut‖ :=
  (unitary w hu).symm.norm_map _

lemma inner_cuspPoincareL2 (hv : 0 < v) (f : Lp ℂ 2 (quotientArea (u * v)))
    (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    inner ℂ f (cuspPoincareL2 w hu hv n hφ hb hcut) =
      inner ℂ (unitary w hu f) (poincareL2 (Nat.mul_pos hu hv) n hφ hb hcut) := by
  exact ((unitary w hu).inner_map_eq_flip f _).symm

end

end Erdos287.MaassPoincare.CuspTransport
