module

public import Erdos287.MaassPoincare.SmallBandCompactness.CellHardy

@[expose] public section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set SpectralGap
open scoped Pointwise

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Sharp full-surface coercivity before completion, with one fixed genuine compact core. -/
theorem smooth_global_hardy {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (henergy : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N)) :
    (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) ≤
      4 * (∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) +
      6 * (∫ z in congruenceCore N 4 ∩ congruenceDomain N, ‖F.val z‖ ^ 2) := by
  letI : NeZero N := ⟨hN.ne'⟩
  letI := Fintype.ofFinite (CongruenceCoset N)
  have hmass : IntegrableOn (fun z => ‖F.val z‖ ^ 2) (congruenceDomain N) :=
    (memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2
  have hcellsub (q : CongruenceCoset N) : q.out • ModularGroup.fdo ⊆ congruenceDomain N :=
    subset_iUnion (fun p : CongruenceCoset N => p.out • ModularGroup.fdo) q
  have hcell (q : CongruenceCoset N) :
      (∫ z in ModularGroup.fdo, ‖F.val (q.out • z)‖ ^ 2) ≤
        4 * (∫ z in ModularGroup.fdo, PeriodizationEnergy.energy F.val (q.out • z)) +
        6 * (∫ z in modularTruncation, ‖F.val (q.out • z)‖ ^ 2) := by
    have hc := Hecke.effective_coordinateSmooth F.property.2.1 q.out
    have hm := (integrable_cell_pullback_iff q.out ModularGroup.fdo (fun z => ‖F.val z‖ ^ 2)).mpr
      (hmass.mono_set (hcellsub q))
    have he := (integrable_cell_pullback_iff q.out ModularGroup.fdo
      (PeriodizationEnergy.energy F.val)).mpr (henergy.mono_set (hcellsub q))
    have hfn : PeriodizationEnergy.energy (fun z => F.val (q.out • z)) =
        (fun z => PeriodizationEnergy.energy F.val (q.out • z)) :=
      funext (Hecke.energy_effective F.property.2.1 q.out)
    have he' : IntegrableOn (PeriodizationEnergy.energy (fun z => F.val (q.out • z)))
        ModularGroup.fdo := by
      rwa [hfn]
    have hh := modular_cell_hardy hc hm he'
    rwa [hfn] at hh
  let D : CongruenceCoset N → Set UpperHalfPlane := fun q => q.out • modularTruncation
  have hDsub (q : CongruenceCoset N) : D q ⊆ q.out • ModularGroup.fdo :=
    Set.smul_set_mono inter_subset_left
  have hDcore (q : CongruenceCoset N) : D q ⊆ congruenceCore N 4 := by
    rintro z ⟨w, hw, rfl⟩
    exact mem_iUnion.mpr ⟨q, w, ⟨ModularGroup.fdo_subset_fd hw.1, hw.2⟩, rfl⟩
  have hDall : (⋃ q, D q) ⊆ congruenceCore N 4 ∩ congruenceDomain N := by
    intro z hz
    obtain ⟨q, hq⟩ := mem_iUnion.mp hz
    exact ⟨hDcore q hq, hcellsub q (hDsub q hq)⟩
  have hDmeas (q : CongruenceCoset N) : MeasurableSet (D q) := by
    change MeasurableSet ((fun z => q.out • z) '' modularTruncation)
    exact (measurableEmbedding_const_smul q.out).measurableSet_image.mpr
      (ModularGroup.isOpen_fdo.measurableSet.inter
        (isClosed_le UpperHalfPlane.continuous_im continuous_const).measurableSet)
  have hDdisj : Pairwise (fun p q => Disjoint (D p) (D q)) := fun p q hpq =>
    (congruenceCells_pairwiseDisjoint N hpq).mono (hDsub p) (hDsub q)
  have hDint (q : CongruenceCoset N) : IntegrableOn (fun z => ‖F.val z‖ ^ 2) (D q) :=
    hmass.mono_set ((hDsub q).trans (hcellsub q))
  have hsumcore : (∑ q : CongruenceCoset N, ∫ z in modularTruncation, ‖F.val (q.out • z)‖ ^ 2) ≤
      ∫ z in congruenceCore N 4 ∩ congruenceDomain N, ‖F.val z‖ ^ 2 := by
    calc
      _ = ∫ z in ⋃ q, D q, ‖F.val z‖ ^ 2 := by
        rw [integral_iUnion_fintype hDmeas hDdisj hDint]
        exact Finset.sum_congr rfl (fun q _ => integral_cell_pullback q.out modularTruncation
          (fun z => ‖F.val z‖ ^ 2))
      _ ≤ _ := setIntegral_mono_set (hmass.mono_set inter_subset_right)
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hDall)
  have hM := integral_congruenceDomain_eq_tsum hmass
  have hE := integral_congruenceDomain_eq_tsum henergy
  rw [tsum_fintype] at hM hE
  have hh := Finset.sum_le_sum (fun q (_ : q ∈ (Finset.univ : Finset (CongruenceCoset N))) => hcell q)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hM, ← hE] at hh
  linarith

end

end Erdos287.MaassPoincare.SmallBandCompactness
