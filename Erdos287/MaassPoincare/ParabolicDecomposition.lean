module

public import Erdos287.MaassPoincare.UnfoldedDomain

@[expose] public section

namespace Erdos287.MaassPoincare

open Set

lemma infinityTranslation_injective (N : ℕ) : Function.Injective (infinityTranslation N) := by
  intro k l he
  let z : UpperHalfPlane := ⟨Complex.I, by simp⟩
  have hh := congrArg (fun h : effectiveInfinity N => (h • z).re) he
  simp only [infinityTranslation_smul, UpperHalfPlane.vadd_re] at hh
  exact_mod_cast add_right_cancel hh

lemma infinityTranslation_surjective (N : ℕ) : Function.Surjective (infinityTranslation N) := by
  intro h
  obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation h
  refine ⟨k, ?_⟩
  apply Subtype.ext
  apply eq_of_smul_eq_smul (α := UpperHalfPlane)
  intro z
  change infinityTranslation N k • z = h • z
  rw [infinityTranslation_smul, hk]

/-- The effective cusp stabilizer is exactly the integer translation group, with no action kernel. -/
noncomputable def infinityIntegerEquiv (N : ℕ) : ℤ ≃ effectiveInfinity N :=
  Equiv.ofBijective (infinityTranslation N) ⟨infinityTranslation_injective N, infinityTranslation_surjective N⟩

lemma effectiveCusp_class_parabolic_mul {N : ℕ} (h : effectiveInfinity N) (g : effectiveGamma0 N) :
    (Quotient.mk _ ((h : effectiveGamma0 N) * g) : EffectiveCuspCoset N) = Quotient.mk _ g := by
  symm
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  simpa only [mul_inv_cancel_right] using h.property

/-- Actual reconstruction of an effective congruence matrix from its cusp coset and integer
translation coordinate. -/
noncomputable def parabolicProduct (N : ℕ) (p : CuspCoset N × ℤ) : effectiveGamma0 N :=
  (infinityTranslation N p.2 : effectiveGamma0 N) * cuspRepresentative p.1

lemma parabolicProduct_injective (N : ℕ) : Function.Injective (parabolicProduct N) := by
  rintro ⟨q, k⟩ ⟨r, l⟩ he
  have hh := congrArg (fun g : effectiveGamma0 N => (Quotient.mk _ g : EffectiveCuspCoset N)) he
  change Quotient.mk _ ((infinityTranslation N k : effectiveGamma0 N) * cuspRepresentative q) =
    Quotient.mk _ ((infinityTranslation N l : effectiveGamma0 N) * cuspRepresentative r) at hh
  rw [effectiveCusp_class_parabolic_mul, effectiveCusp_class_parabolic_mul,
    cuspRepresentative_class, cuspRepresentative_class] at hh
  have hqr := effectiveCuspMap_injective hh
  cases hqr
  have hkl : infinityTranslation N k = infinityTranslation N l := by
    apply Subtype.ext
    exact mul_right_cancel he
  exact Prod.ext rfl (infinityTranslation_injective N hkl)

lemma parabolicProduct_surjective (N : ℕ) : Function.Surjective (parabolicProduct N) := by
  intro g
  obtain ⟨q, hq⟩ := effectiveCuspMap_surjective (N := N) (Quotient.mk _ g)
  have hc : (Quotient.mk _ (cuspRepresentative q) : EffectiveCuspCoset N) = Quotient.mk _ g :=
    (cuspRepresentative_class q).trans hq
  have hr : g * (cuspRepresentative q)⁻¹ ∈ effectiveInfinity N :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact hc)
  let h : effectiveInfinity N := ⟨g * (cuspRepresentative q)⁻¹, hr⟩
  obtain ⟨k, hk⟩ := infinityTranslation_surjective N h
  refine ⟨(q, k), ?_⟩
  change (infinityTranslation N k : effectiveGamma0 N) * cuspRepresentative q = g
  rw [hk]
  exact inv_mul_cancel_right g (cuspRepresentative q)

/-- The true effective congruence group decomposes bijectively into cusp cosets and integer
translations, using the same actual representatives as the Poincaré series. -/
noncomputable def parabolicProductEquiv (N : ℕ) : CuspCoset N × ℤ ≃ effectiveGamma0 N :=
  Equiv.ofBijective (parabolicProduct N) ⟨parabolicProduct_injective N, parabolicProduct_surjective N⟩

@[simp] lemma parabolicProduct_smul (N : ℕ) (q : CuspCoset N) (k : ℤ) (z : UpperHalfPlane) :
    parabolicProduct N (q, k) • z = (k : ℝ) +ᵥ (cuspRepresentative q • z) := by
  rw [parabolicProduct, mul_smul]
  exact infinityTranslation_smul N k _

end Erdos287.MaassPoincare
