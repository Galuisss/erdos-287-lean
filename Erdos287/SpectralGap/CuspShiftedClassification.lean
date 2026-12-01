module

public import Erdos287.SpectralGap.CuspShiftedTests
public import Erdos287.MaassPoincare.ZeroMode.SmallHeight
public import Erdos287.MaassPoincare.ZeroMode.Boundary

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups ContDiff

noncomputable section

lemma exists_regular_of_cuspShifted_test {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) (htest : CuspShiftedTestEquation hN g u) :
    ∃ c : ℝ → ℂ, ContDiffOn ℝ 2 c (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y = c y) ∧
      (∀ y, 0 < y → iteratedDeriv 2 c y = (((1 / y ^ 2 : ℝ) : ℂ)) * c y) ∧
      ∀ b : ℝ, 0 < b → IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici b) := by
  have hV : ContinuousOn (fun y : ℝ => ((1 / y ^ 2 : ℝ) : ℂ)) (Ioi (0 : ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun y hy => pow_ne_zero _ (ne_of_gt hy)))
  obtain ⟨c, hc, hae, hode⟩ := exists_contDiff_two_rep_of_weak_ode
    (normalizedL2Cusp_fourier_locallyIntegrable hN g u 0) hV (fun φ hφ hcut => by
      obtain ⟨b, B, hb, hcut⟩ := hcut
      exact cusp_weakODE_of_shifted_test hN g u htest hφ hb hcut)
  refine ⟨c, hc, hae, hode, fun b hb => ?_⟩
  apply (normalizedL2Cusp_fourier_tail hN g u 0 hb).1.congr
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ici] with y hy hyb
  rw [hy (hb.trans_le hyb)]

/-- Small-height packing eliminates every negative Euler branch in each actual normalized
cusp coordinate of every original quotient vector. -/
lemma normalizedCusp_coefficient_eq_zero_of_negative_power {N : ℕ} (hN : 0 < N)
    (g : SL(2, ℤ)) (u : Lp ℂ 2 (quotientArea N)) {a : ℝ} (ha : a < 0) (ρ : ℂ)
    (hρ : ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y =
      ρ * ZeroMode.power a y) : ρ = 0 := by
  apply ZeroMode.coefficient_eq_zero_of_small_height_mass_bound ha ρ (Real.pi / N)
    ((N : ℝ) * ‖u‖ ^ 2)
  intro b hb
  have heq : (fun y : ℝ => ‖heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y / (y : ℂ)‖ ^ 2)
      =ᵐ[volume.restrict (Ici b)] (fun y => ‖ρ * ZeroMode.power a y / (y : ℂ)‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae hρ, ae_restrict_mem measurableSet_Ici] with y hy hyb
    rw [hy (hb.trans_le hyb)]
  rw [← integral_congr_ae heq]
  convert (normalizedL2Cusp_fourier_tail hN g u 0 hb).2 using 1
  field_simp [show (N : ℝ) ≠ 0 by exact_mod_cast hN.ne', hb.ne']

/-- The shifted Euler equation has zero constant term at every actual cusp, proved from both
ends of the genuine cusp-coordinate `L²` bound. -/
theorem normalizedCusp_zeroMode_of_shifted_test {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) (htest : CuspShiftedTestEquation hN g u) :
    ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y = 0 := by
  obtain ⟨c, hc, hae, hode, htail⟩ := exists_regular_of_cuspShifted_test hN g u htest
  let s : ℝ := Real.sqrt (5 / 4)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s ^ 2 = 5 / 4 := Real.sq_sqrt (by norm_num)
  have hs : 1 / 2 < s := by nlinarith
  have hEuler : ∀ y, 0 < y → iteratedDeriv 2 c y =
      ((((s ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * c y) := by
    intro y hy
    rw [hode y hy, hs2]
    norm_num
  obtain ⟨ρ, hρ⟩ := ZeroMode.exists_decaying_power_of_contDiff hspos hc hEuler (htail 1 (by norm_num))
  have hmodel : ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y =
      ρ * ZeroMode.power (1 / 2 - s) y := by
    filter_upwards [hae] with y hy hypos
    exact (hy hypos).trans (hρ y hypos)
  have hρ0 := normalizedCusp_coefficient_eq_zero_of_negative_power hN g u
    (by linarith : 1 / 2 - s < 0) ρ hmodel
  simpa only [hρ0, zero_mul] using hmodel

/-- The actual original surface resolvent preserves the genuine common zero-constant-term
kernel at all normalized modular cusps. -/
theorem surfaceResolvent_mem_allCuspSurfaceSpace {N : ℕ} (hN : 0 < N)
    (f : Lp ℂ 2 (quotientArea N)) (hf : f ∈ allCuspSurfaceSpace hN) :
    surfaceResolvent hN f ∈ allCuspSurfaceSpace hN := by
  rw [mem_allCuspSurfaceSpace_iff]
  intro g b
  apply stripLp_mem_cusp_of_zeroMean b.property
    (normalizedL2CuspLift_memLp hN g (surfaceResolvent hN f) b.property)
  have hz := normalizedCusp_zeroMode_of_shifted_test hN g (surfaceResolvent hN f)
    (surfaceResolvent_cuspShiftedTest hN f hf g)
  filter_upwards [ae_restrict_of_ae hz, ae_restrict_mem measurableSet_Ici] with y hy hyb
  exact hy (b.property.trans_le hyb)

end

end Erdos287.SpectralGap
