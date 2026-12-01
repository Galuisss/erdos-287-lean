import Erdos287.KuznetsovRadial.SameSignSonineCosine

/-! True native entire Bessel bounds for the finite Sonine kernel, including its removable endpoints. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter HolomorphicPoincare
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem norm_besselSeries_le_exp (n : ℕ) (z : ℂ) : ‖besselSeries n z‖ ≤ Real.exp ‖z‖ := by
  have hb (k : ℕ) : ‖natBesselSeriesTerm n k z‖ ≤ ‖z‖ ^ k / (k.factorial : ℝ) :=
    norm_natBesselSeriesTerm_le n k (norm_nonneg z) le_rfl
  have hs : Summable (fun k : ℕ => ‖natBesselSeriesTerm n k z‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (Real.summable_pow_div_factorial ‖z‖)
  have he : (∑' k : ℕ, ‖z‖ ^ k / (k.factorial : ℝ)) = Real.exp ‖z‖ := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ‖z‖).tsum_eq
  change ‖∑' k : ℕ, natBesselSeriesTerm n k z‖ ≤ _
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb (Real.summable_pow_div_factorial ‖z‖)).trans_eq he)

theorem norm_sonineBesselKernel_le {p s r : ℝ} (hs : 0 ≤ s) (hr : r ∈ Icc 0 s) :
    ‖sonineBesselKernel p s r‖ ≤ Real.exp (p ^ 2 * s ^ 2 / 4) := by
  apply (norm_besselSeries_le_exp 1 _).trans
  apply Real.exp_le_exp.mpr
  have ha : 0 ≤ s ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg p) (sq_nonneg r)]

theorem norm_sonineBesselKernel_le_budget {p s r X : ℝ} (hs : 0 ≤ s) (hr : r ∈ Icc 0 s)
    (hp : p ^ 2 * s ^ 2 ≤ X ^ 2) :
    ‖sonineBesselKernel p s r‖ ≤ Real.exp (X ^ 2 / 4) := by
  exact (norm_sonineBesselKernel_le hs hr).trans (Real.exp_le_exp.mpr (by linarith))

end

end Erdos287.KuznetsovRadial
