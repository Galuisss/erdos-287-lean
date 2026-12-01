module

public import Erdos287.SpectralGap.CuspTail
public import Erdos287.MaassPoincare.SurfaceL2Lift

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity

noncomputable section

/-- Exact weighted coordinate integration on the actual high cusp strip. -/
theorem weighted_highStrip_integral {F : UpperHalfPlane → ℂ} {w : ℝ → ℝ}
    {b : ℝ} (hb : 0 < b)
    (hI : IntegrableOn (fun z => z.im ^ 2 * w z.im * ‖F z‖ ^ 2) (highStrip b)) :
    IntegrableOn (fun y => w y * horizontalMass F y) (Ici b) ∧
      (∫ y in Ici b, w y * horizontalMass F y) =
        ∫ z in highStrip b, z.im ^ 2 * w z.im * ‖F z‖ ^ 2 := by
  let H : Set UpperHalfPlane := {z | b ≤ z.im}
  let A : UpperHalfPlane → ℝ := fun z => z.im ^ 2 * w z.im * ‖F z‖ ^ 2
  let f := H.indicator A
  let g := (Ici b).indicator (fun y => w y * horizontalMass F y)
  have hH : MeasurableSet H := (isClosed_le continuous_const UpperHalfPlane.continuous_im).measurableSet
  have hf : IntegrableOn f standardStrip := by
    change Integrable (H.indicator A) (volume.restrict standardStrip)
    rw [integrable_indicator_iff hH, IntegrableOn, Measure.restrict_restrict hH, inter_comm]
    exact hI
  have hfc : IntegrableOn (fun z => (f z : ℂ)) standardStrip := Complex.ofRealCLM.integrable_comp hf
  have hcoord := integrable_coordinateAreaIntegrand hfc
  have hinner (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      (∫ x in Ico (0 : ℝ) 1, coordinateAreaIntegrand (fun z => (f z : ℂ)) (x, y)) = (g y : ℂ) := by
    have heval (x : ℝ) : coordinateAreaIntegrand (fun z => (f z : ℂ)) (x, y) =
        ((if b ≤ y then w y * ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 else 0 : ℝ) : ℂ) := by
      have him : (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)).im = y := by
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
        rfl
      change (1 / y ^ 2 : ℝ) • (f (UpperHalfPlane.ofComplex ⟨x, y⟩) : ℂ) = _
      simp only [f, H, Set.indicator, Set.mem_setOf_eq, him]
      split_ifs with hby
      · dsimp only [A]
        rw [him]
        simp only [Complex.real_smul, ← Complex.ofReal_mul]
        congr 1
        field_simp [ne_of_gt (show 0 < y from hy)]
      · simp only [Complex.ofReal_zero, smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ico (fun x _ => heval x), integral_complex_ofReal]
    change _ = ((if b ≤ y then w y * horizontalMass F y else 0 : ℝ) : ℂ)
    split_ifs
    · rw [integral_const_mul]
      rfl
    · simp only [integral_zero, Complex.ofReal_zero]
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := by
    apply IntegrableOn.congr_fun hcoord.integral_prod_right.re _ measurableSet_Ioi
    intro y hy
    change (∫ x in Ico (0 : ℝ) 1,
      coordinateAreaIntegrand (fun z => (f z : ℂ)) (x, y)).re = g y
    rw [hinner y hy, Complex.ofReal_re]
  have hsub : Ici b ⊆ Ioi (0 : ℝ) := fun y hy => hb.trans_le hy
  have htail : IntegrableOn (fun y => w y * horizontalMass F y) (Ici b) := by
    change Integrable ((Ici b).indicator (fun y => w y * horizontalMass F y))
      (volume.restrict (Ioi (0 : ℝ))) at hg
    rwa [integrable_indicator_iff measurableSet_Ici, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ici, inter_eq_self_of_subset_left hsub] at hg
  refine ⟨htail, ?_⟩
  have hgi : (∫ y in Ioi (0 : ℝ), g y) = ∫ y in Ici b, w y * horizontalMass F y := by
    change (∫ y in Ioi (0 : ℝ), (Ici b).indicator (fun y => w y * horizontalMass F y) y) = _
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_self_of_subset_left hsub]
  have hfi : (∫ z in standardStrip, f z) = ∫ z in highStrip b, A z := by
    change (∫ z in standardStrip, H.indicator A z) = _
    rw [integral_indicator hH, Measure.restrict_restrict hH, inter_comm]
    rfl
  rw [← hgi, ← hfi]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  exact (setIntegral_congr_fun measurableSet_Ioi hinner).symm.trans
    (integral_standardStrip_eq_iterated hfc).symm

end

end Erdos287.SpectralGap
