import Erdos287.BesselConnection.IOrderAnalytic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! A convex order strip and the continuation step for the normalized K/I Wronskian. -/

namespace Erdos287.BesselConnection

noncomputable section

open Set Filter
open scoped Topology

/-- A common holomorphic order strip for the two native Frobenius solutions. -/
def orderStrip : Set ℂ := {ν | -(1 / 2 : ℝ) < ν.re ∧ ν.re < 1 / 2}

lemma isOpen_orderStrip : IsOpen orderStrip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

lemma convex_orderStrip : Convex ℝ orderStrip :=
  (convex_halfSpace_gt Complex.reLm.isLinear (-(1 / 2 : ℝ))).inter
    (convex_halfSpace_lt Complex.reLm.isLinear (1 / 2 : ℝ))

lemma orderStrip_subset_orderDomain : orderStrip ⊆ BesselSeries.orderDomain := fun _ h => h.1

@[simp] lemma neg_mem_orderStrip {ν : ℂ} : -ν ∈ orderStrip ↔ ν ∈ orderStrip := by
  simp only [orderStrip, mem_ofPred_eq, Complex.neg_re]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Constancy on the right half of the strip determines the whole holomorphic Wronskian. -/
theorem eq_one_on_orderStrip {W : ℂ → ℂ} (hW : AnalyticOnNhd ℂ W orderStrip)
    (hpos : ∀ ν ∈ orderStrip, 0 < ν.re → W ν = 1) :
    ∀ ν ∈ orderStrip, W ν = 1 := by
  have hbase : (1 / 4 : ℂ) ∈ orderStrip := by norm_num [orderStrip]
  have hpositive : (1 / 4 : ℂ) ∈ {ν : ℂ | 0 < ν.re} := by norm_num
  have hn : orderStrip ∩ {ν : ℂ | 0 < ν.re} ∈ 𝓝 (1 / 4 : ℂ) :=
    (isOpen_orderStrip.inter (isOpen_lt continuous_const Complex.continuous_re)).mem_nhds
      ⟨hbase, hpositive⟩
  have he : W =ᶠ[𝓝 (1 / 4 : ℂ)] fun _ => (1 : ℂ) := by
    filter_upwards [hn] with ν hν
    exact hpos ν hν.1 hν.2
  exact hW.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    convex_orderStrip.isPreconnected hbase he

end
end Erdos287.BesselConnection
