module

public import Erdos287.MaassPoincare.SmoothDomain
public import Mathlib.LinearAlgebra.LinearPMap

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff

noncomputable section

lemma hyperbolicLaplacian_add {f h : UpperHalfPlane → ℂ}
    (hf : CoordinateSmooth f) (hh : CoordinateSmooth h) (z : UpperHalfPlane) :
    hyperbolicLaplacian (f + h) z = hyperbolicLaplacian f z + hyperbolicLaplacian h z := by
  have hf2 := (hf z).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  have hh2 := (hh z).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  rw [hyperbolicLaplacian_eq_native (hf2.add hh2), hyperbolicLaplacian_eq_native hf2,
    hyperbolicLaplacian_eq_native hh2]
  change (-(z.im ^ 2) : ℝ) •
    (Δ ((fun w => f (UpperHalfPlane.ofComplex w)) + (fun w => h (UpperHalfPlane.ofComplex w))))
      (z : ℂ) = _
  rw [hf2.laplacian_add hh2, smul_add]

lemma hyperbolicLaplacian_smul {f : UpperHalfPlane → ℂ} (hf : CoordinateSmooth f)
    (c : ℂ) (z : UpperHalfPlane) :
    hyperbolicLaplacian (c • f) z = c • hyperbolicLaplacian f z := by
  have hf2 := (hf z).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  have hs : ContDiffAt ℝ 2 (fun w => (c • f) (UpperHalfPlane.ofComplex w)) (z : ℂ) := by
    simpa only [Pi.smul_apply, smul_eq_mul] using contDiffAt_const.mul hf2
  rw [hyperbolicLaplacian_eq_native hs, hyperbolicLaplacian_eq_native hf2]
  change (-(z.im ^ 2) : ℝ) • (Δ (c • (fun w => f (UpperHalfPlane.ofComplex w)))) (z : ℂ) = _
  rw [laplacian_smul c hf2, smul_comm]

/-- The graph consists of actual smooth automorphic representatives and their genuine differential
Laplacians, both square integrable for the true quotient hyperbolic area. -/
def actualLaplacianGraph (N : ℕ) : Submodule ℂ
    (Lp ℂ 2 (quotientArea N) × Lp ℂ 2 (quotientArea N)) where
  carrier := {p | ∃ f h : smoothL2Domain N,
    p = (smoothL2Embedding N f, smoothL2Embedding N h) ∧
      h.val = hyperbolicLaplacian f.val}
  zero_mem' := by
    refine ⟨0, 0, ?_, ?_⟩
    · simp only [map_zero, Prod.zero_eq_mk]
    · funext z
      exact (hyperbolicLaplacian_zero z).symm
  add_mem' := by
    rintro x y ⟨f, h, rfl, he⟩ ⟨F, H, rfl, hE⟩
    refine ⟨f + F, h + H, ?_, ?_⟩
    · simp only [map_add, Prod.mk_add_mk]
    · funext z
      change h.val z + H.val z = hyperbolicLaplacian (f.val + F.val) z
      rw [hyperbolicLaplacian_add f.property.2.1 F.property.2.1, ← he, ← hE]
  smul_mem' := by
    rintro c x ⟨f, h, rfl, he⟩
    refine ⟨c • f, c • h, ?_, ?_⟩
    · simp only [map_smul, Prod.smul_mk]
    · funext z
      change c • h.val z = hyperbolicLaplacian (c • f.val) z
      rw [hyperbolicLaplacian_smul f.property.2.1, ← he]

lemma actualLaplacianGraph_functional (N : ℕ)
    (p : Lp ℂ 2 (quotientArea N) × Lp ℂ 2 (quotientArea N))
    (hp : p ∈ actualLaplacianGraph N) (hz : p.fst = 0) : p.snd = 0 := by
  obtain ⟨f, h, rfl, he⟩ := hp
  have hf : f = 0 := smoothL2Embedding_injective N (by simpa only [map_zero] using hz)
  have hh : h = 0 := by
    apply Subtype.ext
    funext z
    rw [he, hf]
    exact hyperbolicLaplacian_zero z
  simp only [hh, map_zero]

/-- The actual differential Laplacian as a well-defined partial linear operator on the genuine
congruence-surface Hilbert space. Its graph retains actual smooth representatives. -/
def actualLaplacianOperator (N : ℕ) : Lp ℂ 2 (quotientArea N) →ₗ.[ℂ] Lp ℂ 2 (quotientArea N) :=
  (actualLaplacianGraph N).toLinearPMap

lemma actualLaplacianOperator_graph (N : ℕ) :
    (actualLaplacianOperator N).graph = actualLaplacianGraph N :=
  (actualLaplacianGraph N).toLinearPMap_graph_eq (actualLaplacianGraph_functional N)

/-- Every actual compact-height Poincaré vector lies in the true Laplacian graph with the exact
transformed-seed output. -/
lemma poincare_mem_actualLaplacianGraph {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (poincareL2 hN n hφ.continuous hb hcut,
      laplacianSeedL2 hN n hφ hb hcut) ∈ actualLaplacianGraph N := by
  refine ⟨poincareSmoothL2 hN n hφ hb hcut,
    poincareSmoothL2 hN n (laplacianHeight_contDiff n hφ) hb
      (fun _ hy => laplacianHeight_support n φ hcut hy), rfl, ?_⟩
  funext z
  exact (hyperbolicLaplacian_series_eq hN n hφ hb (fun _ hy => (hcut _ hy).1) z).symm

end

end Erdos287.MaassPoincare
