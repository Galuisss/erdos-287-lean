module

public import Erdos287.MaassPoincare.SmallBandCompactness.Hardy
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Sharp full-profile cusp coercivity on a Euclidean product chart, with hyperbolic `L²` weight. -/
theorem product_hardy_collar {X E : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f f' : X → ℝ → E} {a : ℝ} (ha : 0 < a)
    (hf : ∀ x, ContinuousOn (f x) (Ici a)) (hf' : ∀ x, ContinuousOn (f' x) (Ici a))
    (hder : ∀ x y, y ∈ Ici a → HasDerivAt (f x) (f' x y) y)
    (hmass : Integrable (fun p : X × ℝ => ‖f p.1 p.2‖ ^ 2 / p.2 ^ 2)
      (μ.prod (volume.restrict (Ici a))))
    (henergy : Integrable (fun p : X × ℝ => ‖f' p.1 p.2‖ ^ 2)
      (μ.prod (volume.restrict (Ici a)))) :
    (∫ p : X × ℝ, ‖f p.1 p.2‖ ^ 2 / p.2 ^ 2 ∂μ.prod (volume.restrict (Ici a))) ≤
      4 * (∫ p : X × ℝ, ‖f' p.1 p.2‖ ^ 2 ∂μ.prod (volume.restrict (Ici a))) +
      5 * (∫ p : X × ℝ, ‖f p.1 p.2‖ ^ 2 / p.2 ^ 2
        ∂μ.prod (volume.restrict (Icc a (2 * a)))) := by
  have hcollar : Integrable (fun p : X × ℝ => ‖f p.1 p.2‖ ^ 2 / p.2 ^ 2)
      (μ.prod (volume.restrict (Icc a (2 * a)))) :=
    hmass.mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono (fun _ hy => hy.1) le_rfl))
  rw [integral_prod _ hmass, integral_prod _ henergy, integral_prod _ hcollar,
    ← integral_const_mul, ← integral_const_mul, ← integral_add
      (henergy.integral_prod_left.const_mul _) (hcollar.integral_prod_left.const_mul _)]
  apply integral_mono_ae hmass.integral_prod_left
    ((henergy.integral_prod_left.const_mul _).add (hcollar.integral_prod_left.const_mul _))
  filter_upwards [hmass.prod_right_ae, henergy.prod_right_ae] with x hm he
  have hh := hardy_tail_collar ha (hf x) (hf' x) (hder x) hm he
  rwa [intervalIntegral.integral_of_le (show a ≤ 2 * a by linarith),
    ← integral_Icc_eq_integral_Ioc] at hh

end

end Erdos287.MaassPoincare.SmallBandCompactness
