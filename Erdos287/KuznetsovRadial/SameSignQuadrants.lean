import Erdos287.KuznetsovRadial.SameSignFourierPairing

/-! Exact positive-quadrant decomposition of an absolutely integrable full real pairing. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

theorem integral_eq_positive_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f) :
    (∫ x : ℝ, f x) = ∫ x : ℝ in Ioi 0, f x + f (-x) := by
  have hn : (∫ x : ℝ in Ioi 0, f (-x)) = ∫ x : ℝ in Iic 0, f x := by
    simpa only [neg_zero] using integral_comp_neg_Ioi 0 f
  rw [integral_add hf.integrableOn hf.comp_neg.integrableOn, hn, add_comm]
  exact (intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn).symm

theorem integral_eq_positive_quadrants {f : ℝ × ℝ → ℂ}
    (hi : Integrable f (volume.prod volume)) (hf : ∀ u : ℝ, Integrable (fun v : ℝ => f (u, v))) :
    (∫ p : ℝ × ℝ, f p ∂volume.prod volume) =
      ∫ u : ℝ in Ioi 0, ∫ v : ℝ in Ioi 0,
        (f (u, v) + f (u, -v)) + (f (-u, v) + f (-u, -v)) := by
  rw [integral_prod _ hi, integral_eq_positive_pair hi.integral_prod_left]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [integral_eq_positive_pair (hf u), integral_eq_positive_pair (hf (-u))]
  simpa only [Pi.add_apply] using
    (integral_add ((hf u).integrableOn.add (hf u).comp_neg.integrableOn)
      ((hf (-u)).integrableOn.add (hf (-u)).comp_neg.integrableOn)).symm

end

end Erdos287.KuznetsovRadial
