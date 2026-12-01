module

public import Erdos287.MaassPoincare.SmallBandCompactness.ProductHardy
public import Erdos287.MaassPoincare.SmallBandCompactness.RectangleCoordinates
public import Erdos287.MaassPoincare.FourierODE

@[expose] public section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma productAreaIntegrand_mass (F : UpperHalfPlane → ℂ) (p : ℝ × ℝ) :
    productAreaIntegrand (fun z => ‖F z‖ ^ 2) p =
      ‖F (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩)‖ ^ 2 / p.2 ^ 2 := by
  simp only [productAreaIntegrand, planarAreaIntegrand, Complex.measurableEquivRealProd_symm_apply,
    smul_eq_mul, div_eq_mul_inv, mul_comm, mul_one]

lemma productAreaIntegrand_vertical (F : UpperHalfPlane → ℂ) (p : ℝ × ℝ) (hp : 0 < p.2) :
    productAreaIntegrand (fun z => z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2) p =
      ‖verticalDerivative F (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩)‖ ^ 2 := by
  simp only [productAreaIntegrand, planarAreaIntegrand, Complex.measurableEquivRealProd_symm_apply,
    smul_eq_mul]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨p.1, p.2⟩ : ℂ)) hp]
  change (1 / p.2 ^ 2) * (p.2 ^ 2 * _) = _
  field_simp

/-- The full smooth profile on an actual hyperbolic cusp rectangle satisfies sharp coercivity
with a compact collar. -/
theorem rectangle_hardy_collar {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {J : Set ℝ} (hJ : MeasurableSet J) {a : ℝ} (ha : 0 < a)
    (hmass : IntegrableOn (fun z => ‖F z‖ ^ 2) (rectangle J (Ici a)))
    (henergy : IntegrableOn (fun z => z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2)
      (rectangle J (Ici a))) :
    (∫ z in rectangle J (Ici a), ‖F z‖ ^ 2) ≤
      4 * (∫ z in rectangle J (Ici a), z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2) +
      5 * (∫ z in rectangle J (Icc a (2 * a)), ‖F z‖ ^ 2) := by
  have hpos : Ici a ⊆ Ioi (0 : ℝ) := fun _ hy => ha.trans_le hy
  have hpos' : Icc a (2 * a) ⊆ Ioi (0 : ℝ) := fun _ hy => ha.trans_le hy.1
  have hmassfn : productAreaIntegrand (fun z => ‖F z‖ ^ 2) =
      (fun p : ℝ × ℝ => ‖F (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩)‖ ^ 2 / p.2 ^ 2) :=
    funext (productAreaIntegrand_mass F)
  have hm := (integrable_rectangle_iff_product hJ measurableSet_Ici hpos (fun z => ‖F z‖ ^ 2)).mp hmass
  rw [hmassfn] at hm
  have hv := (integrable_rectangle_iff_product hJ measurableSet_Ici hpos _).mp henergy
  have hae : productAreaIntegrand (fun z => z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2) =ᵐ[
      (volume.restrict J).prod (volume.restrict (Ici a))]
      (fun p : ℝ × ℝ => ‖verticalDerivative F (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩)‖ ^ 2) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ici)] with p hp
    exact productAreaIntegrand_vertical F p (hpos hp)
  have hv' := hv.congr hae
  have hc (x : ℝ) : ContinuousOn (fun y => F (UpperHalfPlane.ofComplex ⟨x, y⟩)) (Ici a) :=
    fun y hy => (hF.vertical x y (hpos hy)).continuousAt.continuousWithinAt
  have hdc (x : ℝ) : ContinuousOn
      (fun y => verticalDerivative F (UpperHalfPlane.ofComplex ⟨x, y⟩)) (Ici a) :=
    fun y hy => (hF.verticalDerivative.vertical x y (hpos hy)).continuousAt.continuousWithinAt
  have hd (x y : ℝ) (hy : y ∈ Ici a) :
      HasDerivAt (fun t => F (UpperHalfPlane.ofComplex ⟨x, t⟩))
        (verticalDerivative F (UpperHalfPlane.ofComplex ⟨x, y⟩)) y := by
    rw [verticalDerivative_eq_deriv hF x y (hpos hy)]
    exact ((hF.vertical x y (hpos hy)).differentiableAt (by simp)).hasDerivAt
  have hh := product_hardy_collar (μ := volume.restrict J) ha hc hdc hd hm hv'
  rw [integral_rectangle_eq_product hJ measurableSet_Ici hpos,
    integral_rectangle_eq_product hJ measurableSet_Ici hpos,
    integral_rectangle_eq_product hJ measurableSet_Icc hpos']
  rw [hmassfn]
  rw [integral_congr_ae hae]
  exact hh

end

end Erdos287.MaassPoincare.SmallBandCompactness
