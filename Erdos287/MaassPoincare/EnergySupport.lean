module

public import Erdos287.MaassPoincare.CuspEnergy
public import Erdos287.MaassPoincare.SmoothDomain
public import Erdos287.MaassPoincare.GradientSeries

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff MatrixGroups

lemma CoordinateSmooth.coordinateDerivative_continuous {f : UpperHalfPlane → ℂ}
    (hf : CoordinateSmooth f) : Continuous (coordinateDerivative f) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact ((hf z).continuousAt_fderiv (by simp)).comp UpperHalfPlane.continuous_coe.continuousAt

lemma dirichletDensity_continuous {f h : UpperHalfPlane → ℂ}
    (hf : CoordinateSmooth f) (hh : CoordinateSmooth h) : Continuous (dirichletDensity f h) := by
  have hdf := hf.coordinateDerivative_continuous
  have hdh := hh.coordinateDerivative_continuous
  unfold dirichletDensity
  fun_prop

lemma dirichletDensity_seed_support (n : ℤ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (F : UpperHalfPlane → ℂ) {b B : ℝ}
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) {z : UpperHalfPlane}
    (hz : dirichletDensity (seed n φ) F z ≠ 0) : b ≤ z.im ∧ z.im ≤ B := by
  by_cases hp : φ z.im = 0
  · by_cases hd : deriv φ z.im = 0
    · apply False.elim
      apply hz
      simp only [dirichletDensity, coordinateDerivative_seed_one n hφ,
        coordinateDerivative_seed_I n hφ, hp, hd, zero_mul, zero_add, smul_zero]
    · exact deriv_support_height_interval φ hcut hd
  · exact hcut z.im hp

lemma integrableOn_standardStrip_of_height_support {f : UpperHalfPlane → ℂ}
    (hf : Continuous f) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ z, f z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) : IntegrableOn f standardStrip := by
  have hbox : IntegrableOn f (heightBox b B) :=
    hf.continuousOn.integrableOn_compact (isCompact_heightBox hb B)
  apply hbox.of_forall_sdiff_eq_zero measurableSet_standardStrip
  intro z hz
  by_contra hn
  exact hz.2 ⟨⟨hz.1.1, hz.1.2.le⟩, hcut z hn⟩

lemma integrableOn_dirichletDensity_seed_smooth (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (dirichletDensity (seed n φ) F) standardStrip :=
  integrableOn_standardStrip_of_height_support
    (dirichletDensity_continuous (seed_coordinate_contDiffAt n hφ) hF) hb
    (fun _ hz => dirichletDensity_seed_support n hφ F hcut hz)

lemma dirichletDensity_term_representative {N : ℕ} (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (F : smoothL2Domain N) (q : CuspCoset N) (z : UpperHalfPlane) :
    dirichletDensity (term n φ q) F.val z =
      dirichletDensity (seed n φ) F.val (cuspRepresentative q • z) := by
  have heT : term n φ q = fun w => seed n φ ((representative q).val • w) :=
    funext (term_representative n φ q)
  have heF : (fun w => F.val ((representative q).val • w)) = F.val :=
    funext (invariant_gamma_of_effective F.property.1 (representative q))
  rw [heT, cuspRepresentative_smul]
  have hs := (seed_coordinate_contDiffAt n hφ ((representative q).val • z)).differentiableAt (by simp)
  have hFs := (F.property.2.1 ((representative q).val • z)).differentiableAt (by simp)
  have hh := dirichletDensity_mobius (representative q).val z hs hFs
  rwa [heF] at hh

lemma dirichletDensity_seed_infinity {N : ℕ} (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (F : smoothL2Domain N) (h : effectiveInfinity N) (z : UpperHalfPlane) :
    dirichletDensity (seed n φ) F.val (h • z) = dirichletDensity (seed n φ) F.val z := by
  obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation h
  have hγ (w : UpperHalfPlane) : (translation N k).val • w = (k : ℝ) +ᵥ w :=
    UpperHalfPlane.modular_T_zpow_smul w k
  have heS : (fun w => seed n φ ((translation N k).val • w)) = seed n φ := by
    funext w
    rw [hγ, seed_translate]
  have heF : (fun w => F.val ((translation N k).val • w)) = F.val :=
    funext (invariant_gamma_of_effective F.property.1 (translation N k))
  have hs := (seed_coordinate_contDiffAt n hφ ((translation N k).val • z)).differentiableAt (by simp)
  have hFs := (F.property.2.1 ((translation N k).val • z)).differentiableAt (by simp)
  have hh := dirichletDensity_mobius (translation N k).val z hs hFs
  rw [heS, heF, hγ] at hh
  rw [hk]
  exact hh.symm

end Erdos287.MaassPoincare
