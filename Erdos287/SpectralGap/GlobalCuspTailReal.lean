module

public import Erdos287.SpectralGap.GlobalCuspTail

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ENNReal

noncomputable section

theorem global_cusp_tail_integral_le {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hCusp : IsAllCuspidal hN F) {H : ℝ} (hH : 0 < H) :
    (∫ z in congruenceDomain N \ congruenceCore N H, ‖F.val z‖ ^ 2) ≤
      2 * (Nat.card (CongruenceCoset N) : ℝ) * cuspTailFactor N H *
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  let E := ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z
  let A := cuspTailFactor N H * E
  have hA : 0 ≤ A := by
    dsimp only [A]
    rw [cuspTailFactor_eq hN hH]
    exact mul_nonneg (by positivity) (integral_nonneg (PeriodizationEnergy.energy_nonneg _))
  have hMass : IntegrableOn (fun z => ‖F.val z‖ ^ 2) (congruenceDomain N) :=
    (memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2
  have hm := hMass.mono_set (sdiff_subset : congruenceDomain N \ congruenceCore N H ⊆ congruenceDomain N)
  have hb := global_cusp_tail_lintegral_le hN F hE hCusp hH
  change _ ≤ (Nat.card (CongruenceCoset N) : ℝ≥0∞) * (ENNReal.ofReal A + ENNReal.ofReal A) at hb
  rw [← ofReal_integral_eq_lintegral_ofReal hm (Filter.Eventually.of_forall (fun _ => sq_nonneg _)),
    ← ENNReal.ofReal_add hA hA, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hb
  have hh := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hA hA))).mp hb
  dsimp only [A, E] at hh
  nlinarith

theorem global_cusp_tail_integral_le_inverse_square {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hCusp : IsAllCuspidal hN F) {H : ℝ} (hH : 1 ≤ H) :
    (∫ z in congruenceDomain N \ congruenceCore N H, ‖F.val z‖ ^ 2) ≤
      (2 * (Nat.card (CongruenceCoset N) : ℝ) * (N : ℝ) ^ 3 * (1 + Real.pi) / H ^ 2) *
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  apply (global_cusp_tail_integral_le hN F hE hCusp hHpos).trans
  have hp : Real.pi / H ≤ Real.pi := div_le_self Real.pi_pos.le hH
  have hf : cuspTailFactor N H ≤ (N : ℝ) ^ 3 / H ^ 2 * (1 + Real.pi) := by
    rw [cuspTailFactor_eq hN hHpos]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hE0 : 0 ≤ ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z :=
    integral_nonneg (PeriodizationEnergy.energy_nonneg F.val)
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf (show 0 ≤ 2 * (Nat.card (CongruenceCoset N) : ℝ) by positivity))
    hE0
  convert he using 1 <;> ring

end

end Erdos287.SpectralGap
