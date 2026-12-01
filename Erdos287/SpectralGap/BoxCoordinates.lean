module

public import Erdos287.SpectralGap.HighStripCoordinates

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity

noncomputable section

def cuspBox (b B : ℝ) : Set UpperHalfPlane := highStrip b ∩ {z | z.im ≤ B}

lemma measurableSet_cuspBox (b B : ℝ) : MeasurableSet (cuspBox b B) :=
  (measurableSet_highStrip b).inter (isClosed_le UpperHalfPlane.continuous_im continuous_const).measurableSet

lemma cuspBox_subset_heightBox (b B : ℝ) : cuspBox b B ⊆ heightBox b B := by
  rintro z ⟨⟨hzx, hzb⟩, hzB⟩
  exact ⟨⟨hzx.1, hzx.2.le⟩, hzb, hzB⟩

/-- Exact coordinate integration on the genuine bounded cusp rectangle. -/
theorem weighted_box_integral {F : UpperHalfPlane → ℂ} {w : ℝ → ℝ}
    {b B : ℝ} (hb : 0 < b)
    (hI : IntegrableOn (fun z => z.im ^ 2 * w z.im * ‖F z‖ ^ 2) (cuspBox b B)) :
    IntegrableOn (fun y => w y * horizontalMass F y) (Icc b B) ∧
      (∫ y in Icc b B, w y * horizontalMass F y) =
        ∫ z in cuspBox b B, z.im ^ 2 * w z.im * ‖F z‖ ^ 2 := by
  let H : Set UpperHalfPlane := {z | z.im ≤ B}
  let G := H.indicator F
  let A : UpperHalfPlane → ℝ := fun z => z.im ^ 2 * w z.im * ‖F z‖ ^ 2
  have hH : MeasurableSet H := (isClosed_le UpperHalfPlane.continuous_im continuous_const).measurableSet
  have hGa (z : UpperHalfPlane) : z.im ^ 2 * w z.im * ‖G z‖ ^ 2 = H.indicator A z := by
    by_cases hz : z ∈ H <;> simp [G, Set.indicator, hz, A]
  have hG : IntegrableOn (fun z => z.im ^ 2 * w z.im * ‖G z‖ ^ 2) (highStrip b) := by
    simp_rw [hGa]
    change Integrable (H.indicator A) (volume.restrict (highStrip b))
    rw [integrable_indicator_iff hH, IntegrableOn, Measure.restrict_restrict hH, inter_comm]
    exact hI
  have hleft (y : ℝ) (hy : 0 < y) : w y * horizontalMass G y =
      (Iic B).indicator (fun y => w y * horizontalMass F y) y := by
    have hm : horizontalMass G y = if y ≤ B then horizontalMass F y else 0 := by
      have hp (x : ℝ) : ‖G (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 =
          if y ≤ B then ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 else 0 := by
        have him : (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)).im = y := by
          rw [UpperHalfPlane.ofComplex_apply_of_im_pos hy]
          rfl
        simp only [G, H, Set.indicator, Set.mem_setOf_eq, him]
        split_ifs <;> simp
      unfold horizontalMass
      simp_rw [hp]
      split_ifs <;> simp only [integral_zero]
    rw [hm]
    by_cases hyB : y ≤ B <;> simp [Set.indicator, hyB]
  have hAE : (fun y => w y * horizontalMass G y) =ᵐ[volume.restrict (Ici b)]
      (Iic B).indicator (fun y => w y * horizontalMass F y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    exact hleft y (hb.trans_le hy)
  have hset : Iic B ∩ Ici b = Icc b B := by ext y; simp only [mem_inter_iff, mem_Iic, mem_Ici, mem_Icc]; tauto
  obtain ⟨hGi, hGe⟩ := weighted_highStrip_integral (F := G) (w := w) hb hG
  have htarget := hGi.congr hAE
  rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iic, hset] at htarget
  refine ⟨htarget, ?_⟩
  have hLi : (∫ y in Ici b, w y * horizontalMass G y) = ∫ y in Icc b B, w y * horizontalMass F y := by
    rw [integral_congr_ae hAE, integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hset]
  have hRi : (∫ z in highStrip b, z.im ^ 2 * w z.im * ‖G z‖ ^ 2) =
      ∫ z in cuspBox b B, z.im ^ 2 * w z.im * ‖F z‖ ^ 2 := by
    simp_rw [hGa]
    rw [integral_indicator hH, Measure.restrict_restrict hH, inter_comm]
    rfl
  exact hLi.symm.trans (hGe.trans hRi)

end

end Erdos287.SpectralGap
