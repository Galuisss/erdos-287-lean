module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

namespace Erdos287.MaassPoincare.StripFourierDensity

open Set Submodule
open scoped ComplexConjugate

noncomputable section

/-- The genuine compact cylinder with width one and the indicated closed height interval. -/
abbrev Cylinder (b B : ℝ) := AddCircle (1 : ℝ) × Icc b B

/-- Integer horizontal Fourier phase times a real height monomial. -/
def monomial (b B : ℝ) (p : ℤ × ℕ) : C(Cylinder b B, ℂ) where
  toFun z := fourier p.1 z.1 * (z.2.val : ℂ) ^ p.2
  continuous_toFun := ((fourier p.1).continuous.comp continuous_fst).mul
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).pow _)

lemma monomial_zero (b B : ℝ) : monomial b B (0, 0) = 1 := by
  ext z
  simp [monomial]

lemma monomial_mul (b B : ℝ) (p q : ℤ × ℕ) :
    monomial b B p * monomial b B q = monomial b B (p.1 + q.1, p.2 + q.2) := by
  ext z
  simp only [monomial, ContinuousMap.mul_apply, ContinuousMap.coe_mk, fourier_add,
    pow_add]
  ring

lemma monomial_star (b B : ℝ) (p : ℤ × ℕ) :
    star (monomial b B p) = monomial b B (-p.1, p.2) := by
  ext z
  simp [monomial]

/-- The trigonometric-polynomial algebra with polynomial height coefficients. -/
def cylinderAlgebra (b B : ℝ) : StarSubalgebra ℂ C(Cylinder b B, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range (monomial b B))
  star_mem' := by
    change Algebra.adjoin ℂ (range (monomial b B)) ≤
      star (Algebra.adjoin ℂ (range (monomial b B)))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨p, rfl⟩
    exact Algebra.subset_adjoin ⟨(-p.1, p.2), (monomial_star b B p).symm⟩

lemma cylinderAlgebra_span (b B : ℝ) :
    (cylinderAlgebra b B).toSubalgebra.toSubmodule = span ℂ (range (monomial b B)) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ => id) ?_ ?_ hx
  · exact ⟨(0, 0), monomial_zero b B⟩
  · rintro _ _ _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨(p.1 + q.1, p.2 + q.2), (monomial_mul b B p q).symm⟩

lemma cylinderAlgebra_separatesPoints (b B : ℝ) : (cylinderAlgebra b B).SeparatesPoints := by
  intro x y hxy
  by_cases hfirst : x.1 = y.1
  · refine ⟨_, ⟨monomial b B (0, 1), Algebra.subset_adjoin ⟨(0, 1), rfl⟩, rfl⟩, ?_⟩
    intro he
    apply hxy
    apply Prod.ext hfirst
    apply Subtype.ext
    apply Complex.ofReal_injective
    simpa [monomial, fourier_zero] using he
  · refine ⟨_, ⟨monomial b B (1, 0), Algebra.subset_adjoin ⟨(1, 0), rfl⟩, rfl⟩, ?_⟩
    intro he
    apply hfirst
    have hh : AddCircle.toCircle x.1 = AddCircle.toCircle y.1 := by
      apply Subtype.ext
      simpa [monomial, fourier_one] using he
    exact AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0) hh

lemma span_monomial_closure_eq_top (b B : ℝ) :
    (span ℂ (range (monomial b B))).topologicalClosure = ⊤ := by
  rw [← cylinderAlgebra_span]
  exact congrArg (Subalgebra.toSubmodule ∘ StarSubalgebra.toSubalgebra)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      (cylinderAlgebra b B) (cylinderAlgebra_separatesPoints b B))

/-- Uniform finite Fourier-height-polynomial approximation on the actual compact cylinder. -/
lemma exists_uniform_polynomial (b B : ℝ) (F : C(Cylinder b B, ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : (ℤ × ℕ) →₀ ℂ,
      ‖F - a.sum (fun p c => c • monomial b B p)‖ < ε := by
  have hF : F ∈ (span ℂ (range (monomial b B))).topologicalClosure := by
    rw [span_monomial_closure_eq_top]
    trivial
  obtain ⟨G, hG, hFG⟩ := Metric.mem_closure_iff.mp hF ε hε
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hG
  exact ⟨a, by simpa only [dist_eq_norm, norm_sub_rev] using hFG⟩

end

end Erdos287.MaassPoincare.StripFourierDensity
