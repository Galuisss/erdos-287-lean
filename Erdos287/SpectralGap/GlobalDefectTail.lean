module

public import Erdos287.SpectralGap.CuspDefectTail

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped Pointwise ENNReal MatrixGroups

noncomputable section

theorem modular_tail_lintegral_le_of_chart_mass {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N) {H R : ℝ} (hH : 0 < H)
    (hmass : ∀ g : SL(2, ℤ),
      (∫ z in highStrip (H / (N : ℝ)), ‖modularCuspChart hN F g z‖ ^ 2) ≤ R)
    (g : effectiveModular) :
    (∫⁻ z in g • highStrip H, ENNReal.ofReal (‖F.val z‖ ^ 2)) ≤ ENNReal.ofReal R := by
  have hb : 0 < H / (N : ℝ) := div_pos hH (by exact_mod_cast hN)
  have hm := (normalized_cusp_square_mass_bound hN F (effectiveRepresentative g) hb).1
  calc
    _ = ∫⁻ z in highStrip H, ENNReal.ofReal (‖F.val (g • z)‖ ^ 2) := by
      have hh := (effective_measurePreserving g).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) (fun z => ENNReal.ofReal (‖F.val z‖ ^ 2)) (highStrip H)
      rw [Set.image_smul] at hh
      exact hh.symm
    _ ≤ ∫⁻ z in widthDilation hN • highStrip (H / (N : ℝ)),
        ENNReal.ofReal (‖F.val (g • z)‖ ^ 2) :=
      lintegral_mono_set (highStrip_subset_widthDilation hN H)
    _ = ∫⁻ z in highStrip (H / (N : ℝ)),
        ENNReal.ofReal (‖F.val (g • (widthDilation hN • z))‖ ^ 2) := by
      have hh := (widthDilation_measurePreserving hN).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) (fun z => ENNReal.ofReal (‖F.val (g • z)‖ ^ 2))
        (highStrip (H / (N : ℝ)))
      rw [Set.image_smul] at hh
      exact hh.symm
    _ = ∫⁻ z in highStrip (H / (N : ℝ)),
        ENNReal.ofReal (‖modularCuspChart hN F (effectiveRepresentative g) z‖ ^ 2) := by
      apply lintegral_congr
      intro z
      rw [modularCuspChart, effectiveRepresentative_smul]
    _ = ENNReal.ofReal (∫ z in highStrip (H / (N : ℝ)),
        ‖modularCuspChart hN F (effectiveRepresentative g) z‖ ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal hm (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hmass (effectiveRepresentative g))

theorem global_tail_integral_le_of_chart_mass {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N) {H R : ℝ} (hH : 0 < H) (hR : 0 ≤ R)
    (hmass : ∀ g : SL(2, ℤ),
      (∫ z in highStrip (H / (N : ℝ)), ‖modularCuspChart hN F g z‖ ^ 2) ≤ R) :
    (∫ z in congruenceDomain N \ congruenceCore N H, ‖F.val z‖ ^ 2) ≤
      2 * (Nat.card (CongruenceCoset N) : ℝ) * R := by
  letI : NeZero N := ⟨hN.ne'⟩
  letI := Fintype.ofFinite (CongruenceCoset N)
  have hsub : congruenceDomain N \ congruenceCore N H ⊆ congruenceCuspTail N H := by
    intro z hz
    exact (congruenceDomain_subset_core_union_tail N H hz.1).resolve_left hz.2
  have hbound : (∫⁻ z in congruenceDomain N \ congruenceCore N H,
      ENNReal.ofReal (‖F.val z‖ ^ 2)) ≤ (Nat.card (CongruenceCoset N) : ℝ≥0∞) *
        (ENNReal.ofReal R + ENNReal.ofReal R) := by
    apply (lintegral_mono_set hsub).trans
    unfold congruenceCuspTail
    apply (lintegral_iUnion_le _ _).trans
    calc
      _ ≤ ∑' q : CongruenceCoset N,
          ((∫⁻ z in q.out • highStrip H, ENNReal.ofReal (‖F.val z‖ ^ 2)) +
            ∫⁻ z in (q.out * leftStripShift) • highStrip H, ENNReal.ofReal (‖F.val z‖ ^ 2)) :=
        ENNReal.tsum_le_tsum (fun q => lintegral_union_le _ _ _)
      _ ≤ ∑' _q : CongruenceCoset N, (ENNReal.ofReal R + ENNReal.ofReal R) :=
        ENNReal.tsum_le_tsum (fun q => add_le_add
          (modular_tail_lintegral_le_of_chart_mass hN F hH hmass q.out)
          (modular_tail_lintegral_le_of_chart_mass hN F hH hmass (q.out * leftStripShift)))
      _ = _ := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  have hMass : IntegrableOn (fun z => ‖F.val z‖ ^ 2) (congruenceDomain N) :=
    (memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2
  have hm := hMass.mono_set (sdiff_subset : congruenceDomain N \ congruenceCore N H ⊆ congruenceDomain N)
  rw [← ofReal_integral_eq_lintegral_ofReal hm (Filter.Eventually.of_forall (fun _ => sq_nonneg _)),
    ← ENNReal.ofReal_add hR hR, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hbound
  have hh := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hR hR))).mp hbound
  nlinarith

/-- Global tightness of ordinary smooth approximants to a vector of the actual all-cusp kernel. -/
theorem global_tail_integral_le_defect_inverse_square {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    {u : Lp ℂ 2 (quotientArea N)} (hu : u ∈ allCuspSurfaceSpace hN)
    {H : ℝ} (hH : 1 ≤ H) :
    (∫ z in congruenceDomain N \ congruenceCore N H, ‖F.val z‖ ^ 2) ≤
      (2 * (Nat.card (CongruenceCoset N) : ℝ) * (N : ℝ) * (1 + Real.pi)) *
          ‖smoothL2Embedding N F - u‖ ^ 2 +
        (2 * (Nat.card (CongruenceCoset N) : ℝ) * (N : ℝ) ^ 3 * (1 + Real.pi) / H ^ 2) *
          ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  let E := ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z
  let d := ‖smoothL2Embedding N F - u‖ ^ 2
  let R := (N : ℝ) * (1 + Real.pi) * d + ((N : ℝ) ^ 3 / H ^ 2 * (1 + Real.pi)) * E
  have hE0 : 0 ≤ E := integral_nonneg (PeriodizationEnergy.energy_nonneg _)
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  have hR : 0 ≤ R := by dsimp [R, d]; positivity
  have htail := global_tail_integral_le_of_chart_mass hN F hHpos hR (fun g => by
    have hb : 0 < H / (N : ℝ) := div_pos hHpos (by exact_mod_cast hN)
    have ht := normalized_cusp_tail_le_defect_add_energy hN F hE hu g hb
    change _ ≤ ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * (H / (N : ℝ))))) * d +
      cuspTailFactor N H * E at ht
    have hm : (N : ℝ) * (H / (N : ℝ)) = H := by
      field_simp [show (N : ℝ) ≠ 0 by exact_mod_cast hN.ne']
    rw [hm] at ht
    apply ht.trans
    have hp : Real.pi / H ≤ Real.pi := div_le_self Real.pi_pos.le hH
    have hc : (N : ℝ) * (1 + Real.pi / H) ≤ (N : ℝ) * (1 + Real.pi) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hf : cuspTailFactor N H ≤ (N : ℝ) ^ 3 / H ^ 2 * (1 + Real.pi) := by
      rw [cuspTailFactor_eq hN hHpos]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hf hE0))
  convert htail using 1 <;> dsimp [R, d, E] <;> ring

end

end Erdos287.SpectralGap
