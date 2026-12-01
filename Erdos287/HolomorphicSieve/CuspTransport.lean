module

public import Erdos287.HolomorphicSieve.Fixed
public import Erdos287.MaassPoincare.CuspTransport.Quotient
public import Mathlib.NumberTheory.ModularForms.NormTrace

/-! Genuine Atkin–Lehner transport of native holomorphic cusp forms. -/

@[expose] public section

namespace Erdos287.HolomorphicSieve

noncomputable section

open MeasureTheory Set MaassPoincare UpperHalfPlane CuspNormalizer ConjAct
open scoped MatrixGroups Pointwise ModularForm

variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u)

def normalizerGL : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ (w.element hu)

lemma mapGL_realEmbedding (g : SL(2, ℤ)) :
    Matrix.SpecialLinearGroup.mapGL ℝ (CuspNormalizer.realEmbedding g) =
      Matrix.SpecialLinearGroup.mapGL ℝ g := by
  ext i j
  simp [CuspNormalizer.realEmbedding, Matrix.SpecialLinearGroup.mapGL]

lemma nativeGamma_le_conjugate :
    (CongruenceSubgroup.Gamma0 (u * v) : Subgroup (GL (Fin 2) ℝ)) ≤
      toConjAct (normalizerGL w hu)⁻¹ •
        (CongruenceSubgroup.Gamma0 (u * v) : Subgroup (GL (Fin 2) ℝ)) := by
  intro γ hγ
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, toConjAct_smul]
  obtain ⟨g, hg, rfl⟩ := hγ
  obtain ⟨δ, hδ, he⟩ := w.conjugate_exists hu g hg
  refine ⟨δ, hδ, ?_⟩
  have hh := congrArg (Matrix.SpecialLinearGroup.mapGL ℝ) he
  simpa only [map_mul, map_inv, mapGL_realEmbedding, normalizerGL] using hh.symm

def cuspTranslate {k : ℕ} (f : Forms (u * v) k) : Forms (u * v) k :=
  CuspForm.restrict (nativeGamma_le_conjugate w hu) (CuspForm.translate f (normalizerGL w hu))

lemma cuspTranslate_coe {k : ℕ} (f : Forms (u * v) k) :
    (cuspTranslate w hu f : UpperHalfPlane → ℂ) = (f : UpperHalfPlane → ℂ) ∣[(k : ℤ)] normalizerGL w hu := rfl

lemma petersson_cuspTranslate {k : ℕ} (f g : Forms (u * v) k) (z : UpperHalfPlane) :
    petersson (k : ℤ) (cuspTranslate w hu f) (cuspTranslate w hu g) z =
      petersson (k : ℤ) f g (w.element hu • z) := by
  rw [cuspTranslate_coe, cuspTranslate_coe, petersson_slash]
  simp [normalizerGL, UpperHalfPlane.σ, -Matrix.SpecialLinearGroup.map_apply_coe]
  rfl

lemma petersson_invariant {N k : ℕ} (f g : Forms N k) (γ : effectiveGamma0 N) (z : UpperHalfPlane) :
    petersson (k : ℤ) f g (γ • z) = petersson (k : ℤ) f g z := by
  obtain ⟨γ, rfl⟩ := gammaEffectiveProjection_surjective N γ
  rw [gammaEffectiveProjection_smul]
  have hmem : (γ.val : GL (Fin 2) ℝ) ∈
      (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := ⟨γ.val, γ.property, rfl⟩
  exact SlashInvariantFormClass.petersson_smul (f := f) (f' := g) (τ := z) hmem

lemma integral_petersson_cuspTranslate {k : ℕ} (f g : Forms (u * v) k) :
    (∫ z in congruenceDomain (u * v),
      petersson (k : ℤ) (cuspTranslate w hu f) (cuspTranslate w hu g) z) =
        ∫ z in congruenceDomain (u * v), petersson (k : ℤ) f g z := by
  simp_rw [petersson_cuspTranslate]
  change (∫ z in congruenceDomain (u * v), petersson (k : ℤ) f g
    (CuspTransport.halfPlaneEquiv w hu z)) = _
  have hmp : MeasurePreserving (CuspTransport.halfPlaneEquiv w hu) volume volume := w.measurePreserving hu
  rw [← hmp.setIntegral_image_emb (CuspTransport.halfPlaneEquiv w hu).measurableEmbedding]
  exact (CuspTransport.isFundamentalDomain_image w hu).setIntegral_eq
    (isFundamentalDomain_congruenceDomain (u * v)) (petersson_invariant f g)

lemma peterssonVector_inner {N k : ℕ} [NeZero N] (f g : Forms N k) :
    inner ℂ (peterssonVector f) (peterssonVector g) =
      ∫ z in congruenceDomain N, petersson (k : ℤ) f g z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [peterssonVector_ae f, peterssonVector_ae g] with z hf hg
  rw [hf, hg, weighted_inner]

lemma peterssonVector_inner_cuspTranslate {k : ℕ} [NeZero (u * v)] (f g : Forms (u * v) k) :
    inner ℂ (peterssonVector (cuspTranslate w hu f)) (peterssonVector (cuspTranslate w hu g)) =
      inner ℂ (peterssonVector f) (peterssonVector g) := by
  rw [peterssonVector_inner, peterssonVector_inner, integral_petersson_cuspTranslate]

theorem orthonormal_cuspTranslate {ι : Type*} {k : ℕ} [NeZero (u * v)]
    (f : ι → Forms (u * v) k) (horth : Orthonormal ℂ (fun j => peterssonVector (f j))) :
    Orthonormal ℂ (fun j => peterssonVector (cuspTranslate w hu (f j))) := by
  classical
  rw [orthonormal_iff_ite] at horth ⊢
  intro i j
  rw [peterssonVector_inner_cuspTranslate]
  exact horth i j

theorem fixed_holomorphic_large_sieve_cusp {ι : Type*} {m : ℕ} [NeZero (u * v)] (hv : 0 < v)
    (f : ι → Forms (u * v) (m + 2))
    (horth : Orthonormal ℂ (fun j => peterssonVector (f j)))
    (J : Finset ι) (I : Finset ℕ) (a : ℕ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    ((m + 1).factorial : ℝ) *
      ∑ j ∈ J, ‖∑ n ∈ I, a n * normalizedCoefficient (cuspTranslate w hu (f j)) n‖ ^ 2 ≤
        1000 * (m + 2 : ℕ) * (1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2 :=
  fixed_holomorphic_large_sieve (Nat.mul_pos hu hv) _ (orthonormal_cuspTranslate w hu f horth)
    J I a hP hn hnP

end

end Erdos287.HolomorphicSieve
