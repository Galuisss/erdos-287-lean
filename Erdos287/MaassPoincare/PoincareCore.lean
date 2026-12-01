module

public import Erdos287.MaassPoincare.EnergyLinearity
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

noncomputable section

/-- Actual smooth surface pairs satisfying the proved Dirichlet Green formula against every smooth
`L²` automorphic test function. -/
def greenPairs (N : ℕ) : Submodule ℂ (Lp ℂ 2 (quotientArea N) × Lp ℂ 2 (quotientArea N)) where
  carrier := {p | ∃ f : smoothL2Domain N, p.1 = smoothL2Embedding N f ∧
    ∀ F : smoothL2Domain N,
      IntegrableOn (dirichletDensity f.val F.val) (congruenceDomain N) ∧
      inner ℂ (smoothL2Embedding N F) p.2 =
        ∫ z in congruenceDomain N, dirichletDensity f.val F.val z}
  zero_mem' := by
    refine ⟨0, by simp, fun F => ?_⟩
    have he : dirichletDensity (0 : UpperHalfPlane → ℂ) F.val = 0 :=
      funext (dirichletDensity_zero_left F.val)
    change IntegrableOn (dirichletDensity (0 : UpperHalfPlane → ℂ) F.val) (congruenceDomain N) ∧
      inner ℂ (smoothL2Embedding N F) 0 =
        ∫ z in congruenceDomain N, dirichletDensity (0 : UpperHalfPlane → ℂ) F.val z
    rw [he]
    exact ⟨integrable_zero _ _ _, by simp⟩
  add_mem' := by
    rintro p q ⟨f, hf, hfg⟩ ⟨h, hh, hhg⟩
    refine ⟨f + h, by simp only [Prod.fst_add, hf, hh, map_add], fun F => ?_⟩
    obtain ⟨hfi, hfe⟩ := hfg F
    obtain ⟨hhi, hhe⟩ := hhg F
    have he : dirichletDensity (f + h).val F.val =
        dirichletDensity f.val F.val + dirichletDensity h.val F.val :=
      funext (dirichletDensity_add f.property.2.1 h.property.2.1 F.val)
    rw [he]
    refine ⟨hfi.add hhi, ?_⟩
    change inner ℂ (smoothL2Embedding N F) (p.2 + q.2) =
      ∫ z in congruenceDomain N, dirichletDensity f.val F.val z + dirichletDensity h.val F.val z
    rw [integral_add hfi hhi]
    exact (inner_add_right _ _ _).trans (congrArg₂ (· + ·) hfe hhe)
  smul_mem' := by
    rintro c p ⟨f, hf, hfg⟩
    refine ⟨c • f, by simp only [Prod.smul_fst, hf, map_smul], fun F => ?_⟩
    obtain ⟨hfi, hfe⟩ := hfg F
    have he : dirichletDensity (c • f).val F.val = c • dirichletDensity f.val F.val :=
      funext (dirichletDensity_smul f.property.2.1 c F.val)
    rw [he]
    refine ⟨hfi.smul c, ?_⟩
    change inner ℂ (smoothL2Embedding N F) (c • p.2) =
      ∫ z in congruenceDomain N, c • dirichletDensity f.val F.val z
    rw [integral_smul, inner_smul_right, hfe, smul_eq_mul]

lemma greenPairs_nonnegative {N : ℕ} {p : Lp ℂ 2 (quotientArea N) × Lp ℂ 2 (quotientArea N)}
    (hp : p ∈ greenPairs N) : 0 ≤ (inner ℂ p.1 p.2).re := by
  obtain ⟨f, hf, hfg⟩ := hp
  rw [hf, (hfg f).2]
  simp_rw [dirichletDensity_self]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  exact integral_nonneg (fun _ => by positivity)

lemma greenPairs_symmetric {N : ℕ}
    {p q : Lp ℂ 2 (quotientArea N) × Lp ℂ 2 (quotientArea N)}
    (hp : p ∈ greenPairs N) (hq : q ∈ greenPairs N) :
    inner ℂ p.1 q.2 = conj (inner ℂ q.1 p.2) := by
  obtain ⟨f, hf, hfg⟩ := hp
  obtain ⟨h, hh, hhg⟩ := hq
  rw [hf, hh, (hhg f).2, (hfg h).2, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with z
  exact (dirichletDensity_conj f.val h.val z).symm

/-- The actual Poincaré graph generators, with all analytic data carried by concrete smooth
compact positive-height seeds. -/
def poincareGraphGenerators {N : ℕ} (hN : 0 < N) : Set
    (Lp ℂ 2 (quotientArea N) × Lp ℂ 2 (quotientArea N)) :=
  {p | ∃ (n : ℤ) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (b B : ℝ) (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B),
    p = (poincareL2 hN n hφ.continuous hb hcut, laplacianSeedL2 hN n hφ hb hcut)}

/-- The concrete finite-span Laplacian graph used as the surface differential core. -/
def poincareCoreGraph {N : ℕ} (hN : 0 < N) : Submodule ℂ
    (Lp ℂ 2 (quotientArea N) × Lp ℂ 2 (quotientArea N)) :=
  Submodule.span ℂ (poincareGraphGenerators hN)

lemma poincareCoreGraph_le_actual {N : ℕ} (hN : 0 < N) :
    poincareCoreGraph hN ≤ actualLaplacianGraph N := by
  apply Submodule.span_le.mpr
  rintro p ⟨n, φ, hφ, b, B, hb, hcut, rfl⟩
  exact poincare_mem_actualLaplacianGraph hN n hφ hb hcut

lemma poincareCoreGraph_le_greenPairs {N : ℕ} (hN : 0 < N) :
    poincareCoreGraph hN ≤ greenPairs N := by
  apply Submodule.span_le.mpr
  rintro p ⟨n, φ, hφ, b, B, hb, hcut, rfl⟩
  refine ⟨poincareSmoothL2 hN n hφ hb hcut, rfl, fun F => ?_⟩
  exact ⟨(integrable_and_unfold_dirichletDensity hN n hφ hb hcut F).1,
    smoothL2Embedding_inner_laplacianPoincare hN n hφ hb hcut F⟩

/-- The actual positive Hermitian differential core as a partial linear operator in quotient `L²`. -/
def poincareCoreOperator {N : ℕ} (hN : 0 < N) :
    Lp ℂ 2 (quotientArea N) →ₗ.[ℂ] Lp ℂ 2 (quotientArea N) :=
  (poincareCoreGraph hN).toLinearPMap

lemma poincareCoreOperator_graph {N : ℕ} (hN : 0 < N) :
    (poincareCoreOperator hN).graph = poincareCoreGraph hN :=
  (poincareCoreGraph hN).toLinearPMap_graph_eq
    (fun p hp hz => actualLaplacianGraph_functional N p (poincareCoreGraph_le_actual hN hp) hz)

lemma poincareCoreOperator_le_actual {N : ℕ} (hN : 0 < N) :
    poincareCoreOperator hN ≤ actualLaplacianOperator N := by
  apply LinearPMap.le_of_le_graph
  rw [poincareCoreOperator_graph, actualLaplacianOperator_graph]
  exact poincareCoreGraph_le_actual hN

lemma poincareCoreOperator_mem_graph {N : ℕ} (hN : 0 < N) (x : (poincareCoreOperator hN).domain) :
    (x.val, poincareCoreOperator hN x) ∈ poincareCoreGraph hN := by
  rw [← poincareCoreOperator_graph, LinearPMap.mem_graph_iff]
  exact ⟨x, rfl, rfl⟩

lemma poincareCoreOperator_nonnegative {N : ℕ} (hN : 0 < N) (x : (poincareCoreOperator hN).domain) :
    0 ≤ (inner ℂ x.val (poincareCoreOperator hN x)).re :=
  greenPairs_nonnegative (poincareCoreGraph_le_greenPairs hN (poincareCoreOperator_mem_graph hN x))

lemma poincareCoreOperator_symmetric {N : ℕ} (hN : 0 < N)
    (x y : (poincareCoreOperator hN).domain) :
    inner ℂ (poincareCoreOperator hN x) y.val = inner ℂ x.val (poincareCoreOperator hN y) := by
  have hh := greenPairs_symmetric
    (poincareCoreGraph_le_greenPairs hN (poincareCoreOperator_mem_graph hN x))
    (poincareCoreGraph_le_greenPairs hN (poincareCoreOperator_mem_graph hN y))
  exact (inner_conj_symm (poincareCoreOperator hN x) y.val).symm.trans hh.symm

lemma poincareCoreOperator_formalAdjoint {N : ℕ} (hN : 0 < N) :
    (poincareCoreOperator hN).IsFormalAdjoint (poincareCoreOperator hN) :=
  poincareCoreOperator_symmetric hN

lemma poincareCoreOperator_nonnegative_left {N : ℕ} (hN : 0 < N)
    (x : (poincareCoreOperator hN).domain) :
    0 ≤ (inner ℂ (poincareCoreOperator hN x) x.val).re := by
  change 0 ≤ RCLike.re (inner ℂ (poincareCoreOperator hN x) x.val)
  rw [inner_re_symm]
  exact poincareCoreOperator_nonnegative hN x

end

end Erdos287.MaassPoincare
