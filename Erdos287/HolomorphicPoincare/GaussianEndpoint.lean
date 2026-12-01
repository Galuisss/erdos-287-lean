import Erdos287.HolomorphicPoincare.GaussianGrouping
import Erdos287.HolomorphicPoincare.GaussianBlockLimit

/-! The actual weight-two endpoint inherits exact congruence automorphy from its Gaussian sums. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Filter
open scoped MatrixGroups ModularForm Topology

def weightTwoFunction (N n : ℕ) : UpperHalfPlane → ℂ := groupedGaussianSeries N n 0

theorem gaussianSeries_tendsto_endpoint {N n : ℕ} (hn : 0 < n) (z : UpperHalfPlane) :
    Tendsto (fun ε : ℝ => gaussianSeries N n ε z) (𝓝[>] 0) (𝓝 (weightTwoFunction N n z)) := by
  apply (groupedGaussianSeries_tendsto (N := N) hn z).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (gaussianSeries_eq_grouped n hε z).symm

/-- Exact native weight-two automorphy of the actual endpoint function. -/
theorem weightTwoFunction_slash_invariant {N n : ℕ} (hn : 0 < n)
    (a : CongruenceSubgroup.Gamma0 N) :
    weightTwoFunction N n ∣[(2 : ℤ)] a.val = weightTwoFunction N n := by
  funext z
  rw [ModularForm.SL_slash_apply]
  have hL := (gaussianSeries_tendsto_endpoint (N := N) hn (a.val • z)).mul_const
    (denom a.val z ^ (-(2 : ℤ)))
  have hR := gaussianSeries_tendsto_endpoint (N := N) hn z
  have he : (fun ε : ℝ => gaussianSeries N n ε (a.val • z) * denom a.val z ^ (-(2 : ℤ))) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ => gaussianSeries N n ε z) := by
    apply Filter.Eventually.of_forall
    intro ε
    simpa only [ModularForm.SL_slash_apply] using congrFun (gaussianSeries_slash_invariant n ε a) z
  exact tendsto_nhds_unique (hL.congr' he) hR

def weightTwoSlashInvariantForm {N n : ℕ} (hn : 0 < n) :
    SlashInvariantForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2 where
  toFun := weightTwoFunction N n
  slash_action_eq' γ hγ := by
    obtain ⟨g, hg, rfl⟩ := hγ
    exact weightTwoFunction_slash_invariant hn ⟨g, hg⟩

end

end Erdos287.HolomorphicPoincare
