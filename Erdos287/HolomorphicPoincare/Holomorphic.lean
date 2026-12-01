module

public import Erdos287.HolomorphicPoincare.Convergence
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.MDifferentiable
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Holomorphicity of the actual absolutely convergent Poincaré series. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Set Filter
open scoped MatrixGroups ModularForm Manifold

lemma seed_mdifferentiable (n : ℕ) : MDiff (seed n) := by
  have hf : Differentiable ℂ (fun z : ℂ =>
      Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I) * z)) := by fun_prop
  exact hf.mdifferentiable.comp mdifferentiable_coe

lemma term_mdifferentiable {N : ℕ} (w n : ℕ) (q : CuspCoset N) :
    MDiff (term w n q) := by
  induction q using Quotient.inductionOn with | h g =>
    exact (seed_mdifferentiable n).slash ((2 * w : ℕ) : ℤ) g.val

lemma series_tendstoLocallyUniformlyOn {N w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    TendstoLocallyUniformlyOn
      (fun s : Finset (CuspCoset N) => ↑ₕ(fun z => ∑ q ∈ s, term w n q z))
      (↑ₕ(series N w n)) Filter.atTop {z : ℂ | 0 < z.im} := by
  rw [← upperHalfPlaneSet, ← range_coe, ← image_univ]
  apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _
    (OpenPartialHomeomorph.continuousOn_symm _)
  · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
    exact series_tendstoLocallyUniformly hw n
  · exact fun _ _ => Set.mem_univ _

/-- The true cusp-coset series is holomorphic at every point of the upper half plane. -/
theorem series_mdifferentiable {N w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    MDiff (series N w n) := by
  rw [mdifferentiable_iff]
  apply (series_tendstoLocallyUniformlyOn hw n).differentiableOn _ isOpen_upperHalfPlaneSet
  apply Eventually.of_forall
  intro s
  apply DifferentiableOn.fun_sum
  intro q hq
  exact mdifferentiable_iff.mp (term_mdifferentiable w n q)

/-- The series as a native slash-invariant form for the actual `Γ₀(N)`. -/
def slashInvariantForm (N w n : ℕ) :
    SlashInvariantForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) (2 * w : ℕ) where
  toFun := series N w n
  slash_action_eq' γ hγ := by
    obtain ⟨g, hg, rfl⟩ := hγ
    exact series_slash_invariant w n ⟨g, hg⟩

end

end Erdos287.HolomorphicPoincare
