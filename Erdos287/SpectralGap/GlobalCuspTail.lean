module

public import Erdos287.SpectralGap.CuspCoreGeometry
public import Erdos287.SpectralGap.AllCuspTail

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped Pointwise ENNReal MatrixGroups

noncomputable section

def cuspTailFactor (N : ℕ) (H : ℝ) : ℝ :=
  (1 / (H / (N : ℝ)) ^ 2) * ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * (H / (N : ℝ)))))

/-- The real tail factor has explicit inverse-square decay as the original modular-cell height
increases. -/
lemma cuspTailFactor_eq {N : ℕ} (hN : 0 < N) {H : ℝ} (hH : 0 < H) :
    cuspTailFactor N H = (N : ℝ) ^ 3 / H ^ 2 * (1 + Real.pi / H) := by
  unfold cuspTailFactor
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

theorem modular_cusp_tail_lintegral_le {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hCusp : IsAllCuspidal hN F) (g : effectiveModular) {H : ℝ} (hH : 0 < H) :
    (∫⁻ z in g • highStrip H, ENNReal.ofReal (‖F.val z‖ ^ 2)) ≤
      ENNReal.ofReal (cuspTailFactor N H * ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) := by
  have hb : 0 < H / (N : ℝ) := div_pos hH (by exact_mod_cast hN)
  have hm := (normalized_cusp_square_mass_bound hN F (effectiveRepresentative g) hb).1
  calc
    _ = ∫⁻ z in highStrip H, ENNReal.ofReal (‖F.val (g • z)‖ ^ 2) := by
      have hh := (effective_measurePreserving g).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) (fun z => ENNReal.ofReal (‖F.val z‖ ^ 2)) (highStrip H)
      rw [Set.image_smul] at hh
      exact hh.symm
    _ ≤ ∫⁻ z in widthDilation hN • highStrip (H / (N : ℝ)), ENNReal.ofReal (‖F.val (g • z)‖ ^ 2) :=
      lintegral_mono_set (highStrip_subset_widthDilation hN H)
    _ = ∫⁻ z in highStrip (H / (N : ℝ)), ENNReal.ofReal (‖F.val (g • (widthDilation hN • z))‖ ^ 2) := by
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
    _ ≤ _ := ENNReal.ofReal_le_ofReal (all_cusp_tail_le_energy hN F hE hCusp (effectiveRepresentative g) hb)

/-- The entire genuine cusp tail outside the finite compact core has an explicit mass budget. -/
theorem global_cusp_tail_lintegral_le {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hCusp : IsAllCuspidal hN F) {H : ℝ} (hH : 0 < H) :
    (∫⁻ z in congruenceDomain N \ congruenceCore N H, ENNReal.ofReal (‖F.val z‖ ^ 2)) ≤
      (Nat.card (CongruenceCoset N) : ℝ≥0∞) *
        (ENNReal.ofReal (cuspTailFactor N H * ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) +
          ENNReal.ofReal (cuspTailFactor N H * ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z)) := by
  letI : NeZero N := ⟨hN.ne'⟩
  letI := Fintype.ofFinite (CongruenceCoset N)
  have hsub : congruenceDomain N \ congruenceCore N H ⊆ congruenceCuspTail N H := by
    intro z hz
    exact (congruenceDomain_subset_core_union_tail N H hz.1).resolve_left hz.2
  apply (lintegral_mono_set hsub).trans
  unfold congruenceCuspTail
  apply (lintegral_iUnion_le _ _).trans
  calc
    _ ≤ ∑' q : CongruenceCoset N,
        ((∫⁻ z in q.out • highStrip H, ENNReal.ofReal (‖F.val z‖ ^ 2)) +
          ∫⁻ z in (q.out * leftStripShift) • highStrip H, ENNReal.ofReal (‖F.val z‖ ^ 2)) :=
      ENNReal.tsum_le_tsum (fun q => lintegral_union_le _ _ _)
    _ ≤ ∑' _q : CongruenceCoset N,
        (ENNReal.ofReal (cuspTailFactor N H * ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) +
          ENNReal.ofReal (cuspTailFactor N H * ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z)) :=
      ENNReal.tsum_le_tsum (fun q => add_le_add (modular_cusp_tail_lintegral_le hN F hE hCusp q.out hH)
        (modular_cusp_tail_lintegral_le hN F hE hCusp (q.out * leftStripShift) hH))
    _ = _ := by rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

end

end Erdos287.SpectralGap
