module

public import Erdos287.SpectralGap.CompactBoxCover
public import Erdos287.SpectralGap.FiniteFourierCompact
public import Erdos287.SpectralGap.SurfaceFourierTail

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ENNReal Pointwise

noncomputable section

theorem periodic_integral_compact_le {F : UpperHalfPlane → ℝ} (hF : Continuous F)
    (hn : ∀ z, 0 ≤ F z) (hper : ∀ j : ℤ, ∀ z, F ((j : ℝ) +ᵥ z) = F z)
    {K : Set UpperHalfPlane} (hK : IsCompact K) {b B : ℝ} (hb : 0 < b)
    (J : Finset ℤ) (hcover : K ⊆ ⋃ j : J, integerShift j • cuspBox b B) :
    (∫ z in K, F z) ≤ (J.card : ℝ) * ∫ z in cuspBox b B, F z := by
  have hKi : IntegrableOn F K := hF.continuousOn.integrableOn_compact hK
  have hBi : IntegrableOn F (cuspBox b B) :=
    (hF.continuousOn.integrableOn_compact (isCompact_heightBox hb B)).mono_set (cuspBox_subset_heightBox b B)
  have hh := periodic_lintegral_compact_le (F := fun z => ENNReal.ofReal (F z))
    (fun j z => congrArg ENNReal.ofReal (hper j z)) J hcover
  rw [← ofReal_integral_eq_lintegral_ofReal hKi (Filter.Eventually.of_forall hn),
    ← ofReal_integral_eq_lintegral_ofReal hBi (Filter.Eventually.of_forall hn),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg hn))).mp hh

lemma clippedFourierSynthesis_periodic (I : Finset ℤ) {b B : ℝ} (hbB : b ≤ B)
    (a : I → BoundedContinuousFunction (Icc b B) ℂ) (k : ℤ) (z : UpperHalfPlane) :
    clippedFourierSynthesis I hbB a ((k : ℝ) +ᵥ z) = clippedFourierSynthesis I hbB a z := by
  simp only [clippedFourierSynthesis, BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.mul_apply,
    BoundedContinuousFunction.compContinuous_apply, clippedHeight, ContinuousMap.coe_mk,
    UpperHalfPlane.vadd_im, boundedPhase, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
    UpperHalfPlane.vadd_re]
  apply Finset.sum_congr rfl
  intro n hn
  rw [add_comm (k : ℝ) z.re, phase_add_int]

theorem smooth_compact_fourier_tail_le {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    {S : Set UpperHalfPlane} (hS : IsCompact S) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    (J : Finset ℤ) (hcover : S ⊆ ⋃ j : J, integerShift j • cuspBox b B) (K : ℕ) :
    (K : ℝ) ^ 2 * (∫ z in S, ‖F.val z - clippedPartialSum F (horizontalCutoff K) hb hbB z‖ ^ 2) ≤
      (J.card : ℝ) * ((1 / b ^ 2) * (1 + Real.pi / ((N : ℝ) * b))) *
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  let g := clippedPartialSum F (horizontalCutoff K) hb hbB
  have hc : Continuous (fun z => ‖F.val z - g z‖ ^ 2) := (F.property.2.1.continuous.sub g.continuous).norm.pow 2
  have hp (j : ℤ) (z : UpperHalfPlane) : ‖F.val ((j : ℝ) +ᵥ z) - g ((j : ℝ) +ᵥ z)‖ ^ 2 =
      ‖F.val z - g z‖ ^ 2 := by
    rw [smooth_horizontal_periodic F, show g ((j : ℝ) +ᵥ z) = g z from
      clippedFourierSynthesis_periodic _ _ _ j z]
  have hmass := periodic_integral_compact_le hc (fun _ => sq_nonneg _) hp hS hb J hcover
  calc
    _ ≤ (K : ℝ) ^ 2 * ((J.card : ℝ) * ∫ z in cuspBox b B, ‖F.val z - g z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hmass (sq_nonneg _)
    _ = (J.card : ℝ) * ((K : ℝ) ^ 2 * ∫ z in cuspBox b B, ‖F.val z - g z‖ ^ 2) := by ring
    _ ≤ (J.card : ℝ) * (((1 / b ^ 2) * (1 + Real.pi / ((N : ℝ) * b))) *
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) :=
      mul_le_mul_of_nonneg_left (smooth_box_fourier_tail_le hN F hE hb hbB K) (Nat.cast_nonneg _)
    _ = _ := by ring

end

end Erdos287.SpectralGap
