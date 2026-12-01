module

public import Erdos287.TauCetiPort.SmoothBridge.FourierSlices
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare

noncomputable section

/-- Continuous periodic horocycle rows are determined pointwise by all their actual Fourier
coefficients. Only continuity on the selected row is required. -/
theorem horocycle_eq_of_fourier_eq {F G : UpperHalfPlane → ℂ} {y : ℝ} (hy : 0 < y)
    (hF : Continuous (fun x : ℝ => F (horocyclePoint x y hy)))
    (hG : Continuous (fun x : ℝ => G (horocyclePoint x y hy)))
    (hpF : ∀ (k : ℤ) z, F ((k : ℝ) +ᵥ z) = F z)
    (hpG : ∀ (k : ℤ) z, G ((k : ℝ) +ᵥ z) = G z)
    (he : ∀ n : ℤ, heightFourierCoefficient F n y = heightFourierCoefficient G n y) :
    ∀ x : ℝ, F (horocyclePoint x y hy) = G (horocyclePoint x y hy) := by
  let f : ℝ → ℂ := fun x => F (horocyclePoint x y hy)
  let g : ℝ → ℂ := fun x => G (horocyclePoint x y hy)
  have hf : MemLp f 2 (volume.restrict (Ico (0 : ℝ) 1)) := by
    apply (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr
    exact (hF.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hg : MemLp g 2 (volume.restrict (Ico (0 : ℝ) 1)) := by
    apply (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mpr
    exact (hG.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hae : f =ᵐ[volume.restrict (Ico (0 : ℝ) 1)] g := by
    apply SmoothBridge.ae_eq_of_fourierCoeffOn_eq hf hg
    intro n
    have h := he n
    rw [heightFourierCoefficient_eq_fourierCoeffOn, heightFourierCoefficient_eq_fourierCoeffOn] at h
    have heF : (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩)) = f := by
      funext x
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
      rfl
    have heG : (fun x : ℝ => G (UpperHalfPlane.ofComplex ⟨x, y⟩)) = g := by
      funext x
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
      rfl
    rwa [heF, heG] at h
  have heq := Measure.eqOn_Ico_of_ae_eq volume hae hF.continuousOn hG.continuousOn
  intro x
  have hpfx := hpF (Int.floor x) (horocyclePoint (Int.fract x) y hy)
  have hpgx := hpG (Int.floor x) (horocyclePoint (Int.fract x) y hy)
  rw [← horocyclePoint_add_int] at hpfx hpgx
  have hx : Int.fract x + (Int.floor x : ℝ) = x := by unfold Int.fract; ring
  rw [hx] at hpfx hpgx
  exact hpfx.trans ((heq ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩).trans hpgx.symm)

end

end Erdos287.TauCetiPort.Smooth
