module

public import Erdos287.HolomorphicPoincare.SeparableSubmoduleBasis
public import Erdos287.HolomorphicSieve.Hilbert

/-! A complete orthonormal holomorphic spectral family consisting of actual native cusp forms. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory HolomorphicSieve

def nativePeterssonRange (N k : ℕ) [NeZero N] :
    Submodule ℂ (Lp ℂ 2 (volume.restrict (MaassPoincare.congruenceDomain N))) :=
  (peterssonLinear (N := N) (k := k)).range

def nativePeterssonClosure (N k : ℕ) [NeZero N] :
    Submodule ℂ (Lp ℂ 2 (volume.restrict (MaassPoincare.congruenceDomain N))) :=
  (nativePeterssonRange N k).topologicalClosure

def nativeClosureVector {N k : ℕ} [NeZero N] (f : Forms N k) : nativePeterssonClosure N k :=
  ⟨peterssonVector f, (nativePeterssonRange N k).le_topologicalClosure ⟨f, rfl⟩⟩

/-- The Hilbert basis is chosen inside the true native cusp-form image. -/
structure NativeSpectralBasis (N k : ℕ) [NeZero N] where
  index : Type
  countable : Countable index
  forms : index → Forms N k
  basis : HilbertBasis index ℂ (nativePeterssonClosure N k)
  vectors_eq : ∀ i, nativeClosureVector (forms i) = basis i

theorem exists_nativeSpectralBasis (N k : ℕ) [NeZero N] : Nonempty (NativeSpectralBasis N k) := by
  letI : IsFiniteMeasure (volume.restrict (MaassPoincare.congruenceDomain N)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using volume_congruenceDomain_lt_top N⟩
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι, hι, b, hb⟩ := exists_hilbertBasis_mem_submodule (nativePeterssonRange N k)
  have hforms : ∀ i : ι, ∃ f : Forms N k, peterssonVector f = (b i).val := hb
  choose forms hforms using hforms
  refine ⟨⟨ι, hι, forms, b, fun i => ?_⟩⟩
  apply Subtype.ext
  exact hforms i

def nativeSpectralBasis (N k : ℕ) [NeZero N] : NativeSpectralBasis N k :=
  Classical.choice (exists_nativeSpectralBasis N k)

theorem NativeSpectralBasis.orthonormal {N k : ℕ} [NeZero N] (B : NativeSpectralBasis N k) :
    Orthonormal ℂ (fun i => peterssonVector (B.forms i)) := by
  classical
  have hh := B.basis.orthonormal
  rw [orthonormal_iff_ite] at hh ⊢
  intro i j
  have he := hh i j
  rw [← B.vectors_eq i, ← B.vectors_eq j] at he
  exact he

/-- Actual Petersson Parseval expansion over the selected native holomorphic spectrum. -/
theorem NativeSpectralBasis.hasSum_inner {N k : ℕ} [NeZero N] (B : NativeSpectralBasis N k)
    (f g : Forms N k) :
    HasSum (fun i => inner ℂ (peterssonVector f) (peterssonVector (B.forms i)) *
      inner ℂ (peterssonVector (B.forms i)) (peterssonVector g))
      (inner ℂ (peterssonVector f) (peterssonVector g)) := by
  have hh := B.basis.hasSum_inner_mul_inner (nativeClosureVector f) (nativeClosureVector g)
  have he (i : B.index) := B.vectors_eq i
  simp_rw [← he] at hh
  exact hh

end

end Erdos287.HolomorphicPoincare
