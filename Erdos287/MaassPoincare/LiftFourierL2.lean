module

public import Erdos287.MaassPoincare.LiftCoordinates
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set

lemma heightFourierCoefficient_eq_fourierCoeffOn (F : UpperHalfPlane → ℂ) (n : ℤ) (y : ℝ) :
    heightFourierCoefficient F n y =
      fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
        (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩)) n := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul]
  unfold heightFourierCoefficient
  congr 1
  funext x
  rw [fourier_coe_apply]
  simp only [sub_zero, Complex.ofReal_one, div_one, smul_eq_mul, phase]
  rw [mul_comm]
  congr 1
  congr 1
  ring

lemma surfaceL2Lift_fourier_measurable {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) :
    Measurable (heightFourierCoefficient (surfaceL2Lift u) n) := by
  have hm : Measurable (fun p : ℝ × ℝ => coordinateL2Lift u p * phase (-n) p.1) :=
    (coordinateL2Lift_measurable u).mul ((phase_continuous (-n)).measurable.comp measurable_fst)
  have hi := hm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ico (0 : ℝ) 1))
  have he : (fun y : ℝ => ∫ x in Ico (0 : ℝ) 1, coordinateL2Lift u (x, y) * phase (-n) x) =
      heightFourierCoefficient (surfaceL2Lift u) n := by
    funext y
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rfl
  rw [he] at hi
  exact hi.measurable

lemma norm_heightFourierCoefficient_sq_le (F : UpperHalfPlane → ℂ) (n : ℤ) (y : ℝ)
    (hf : MemLp (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩)) 2 (volume.restrict (Ico (0 : ℝ) 1))) :
    ‖heightFourierCoefficient F n y‖ ^ 2 ≤
      ∫ x in Ico (0 : ℝ) 1, ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 := by
  rw [restrict_Ico_eq_restrict_Ioc] at hf
  have hs := hasSum_sq_fourierCoeffOn (by norm_num : (0 : ℝ) < 1) hf
  have hn := hs.summable.le_tsum n (fun m _ => sq_nonneg _)
  rw [hs.tsum_eq] at hn
  rw [heightFourierCoefficient_eq_fourierCoeffOn]
  simpa only [sub_zero, inv_one, one_smul, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ico_eq_integral_Ioc] using hn

/-- The actual horocycle Fourier coefficient of an arbitrary genuine quotient `L²` vector belongs
to `L²` on every compact positive-height interval. -/
lemma surfaceL2Lift_fourier_memLp_interval {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {b B : ℝ} (hb : 0 < b) :
    MemLp (heightFourierCoefficient (surfaceL2Lift u) n) 2 (volume.restrict (Icc b B)) := by
  have hcoord := coordinateL2Lift_integrable_sq_rectangle hN u (B := B) hb
  have hslices : ∀ᵐ y ∂volume.restrict (Icc b B),
      MemLp (fun x : ℝ => surfaceL2Lift u (UpperHalfPlane.ofComplex ⟨x, y⟩))
        2 (volume.restrict (Ico (0 : ℝ) 1)) := by
    filter_upwards [hcoord.prod_left_ae] with y hy
    apply (memLp_two_iff_integrable_sq_norm ?_).mpr hy
    exact ((coordinateL2Lift_measurable u).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hm : AEStronglyMeasurable (heightFourierCoefficient (surfaceL2Lift u) n)
      (volume.restrict (Icc b B)) := (surfaceL2Lift_fourier_measurable u n).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply hcoord.integral_prod_right.mono' (hm.norm.pow 2)
  filter_upwards [hslices] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact norm_heightFourierCoefficient_sq_le (surfaceL2Lift u) n y hy

lemma surfaceL2Lift_fourier_locallyIntegrableOn {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) :
    LocallyIntegrableOn (heightFourierCoefficient (surfaceL2Lift u) n) (Ioi (0 : ℝ)) := by
  intro y hy
  change 0 < y at hy
  refine ⟨Icc (y / 2) (y + 1), ?_, ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
  · exact (surfaceL2Lift_fourier_memLp_interval hN u n (show 0 < y / 2 by linarith)).integrable (by norm_num)

end Erdos287.MaassPoincare
