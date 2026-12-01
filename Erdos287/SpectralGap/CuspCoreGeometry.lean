module

public import Erdos287.SpectralGap.NormalizedCuspPacking

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped Pointwise MatrixGroups

noncomputable section

def leftStripShift : effectiveModular := effectiveProjection (ModularGroup.T ^ (-1 : ℤ))

def modularCore (H : ℝ) : Set UpperHalfPlane := ModularGroup.fd ∩ {z | z.im ≤ H}

lemma modularCore_subset_two_boxes (H : ℝ) : modularCore H ⊆
    heightBox (1 / 2) H ∪ leftStripShift • heightBox (1 / 2) H := by
  rintro z ⟨hz, hzH⟩
  change z.im ≤ H at hzH
  have hheight := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
  have him : 1 / 2 ≤ z.im := by nlinarith [z.im_pos]
  have hre := abs_le.mp hz.2
  by_cases hzero : 0 ≤ z.re
  · exact Or.inl ⟨⟨hzero, by linarith [hre.2]⟩, him, hzH⟩
  · right
    let w := (1 : ℝ) +ᵥ z
    have hw : w ∈ heightBox (1 / 2) H := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · change 0 ≤ 1 + z.re
        linarith [hre.1]
      · change 1 + z.re ≤ 1
        linarith
      · simpa only [w, UpperHalfPlane.vadd_im] using him
      · simpa only [w, UpperHalfPlane.vadd_im] using hzH
    refine ⟨w, hw, ?_⟩
    change leftStripShift • w = z
    rw [leftStripShift, effectiveProjection_smul, UpperHalfPlane.modular_T_zpow_smul]
    apply UpperHalfPlane.ext
    simp [w, UpperHalfPlane.coe_vadd]

theorem isCompact_modularCore (H : ℝ) : IsCompact (modularCore H) := by
  have hc := (isCompact_heightBox (by norm_num : (0 : ℝ) < 1 / 2) H).union
    ((isCompact_heightBox (by norm_num : (0 : ℝ) < 1 / 2) H).smul leftStripShift)
  exact hc.of_isClosed_subset
    (ModularGroup.isClosed_fd.inter (isClosed_le UpperHalfPlane.continuous_im continuous_const))
    (modularCore_subset_two_boxes H)

lemma modular_tail_subset_two_strips (H : ℝ) : ModularGroup.fdo ∩ {z | H ≤ z.im} ⊆
    highStrip H ∪ leftStripShift • highStrip H := by
  rintro z ⟨hz, hzH⟩
  change H ≤ z.im at hzH
  have hre := abs_lt.mp hz.2
  by_cases hzero : 0 ≤ z.re
  · exact Or.inl ⟨⟨hzero, by linarith [hre.2]⟩, hzH⟩
  · right
    let w := (1 : ℝ) +ᵥ z
    have hw : w ∈ highStrip H := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change 0 ≤ 1 + z.re
        linarith [hre.1]
      · change 1 + z.re < 1
        linarith
      · change H ≤ w.im
        simpa only [w, UpperHalfPlane.vadd_im] using hzH
    refine ⟨w, hw, ?_⟩
    change leftStripShift • w = z
    rw [leftStripShift, effectiveProjection_smul, UpperHalfPlane.modular_T_zpow_smul]
    apply UpperHalfPlane.ext
    simp [w, UpperHalfPlane.coe_vadd]

/-- The actual finite-coset compact truncation of the original congruence domain. -/
def congruenceCore (N : ℕ) (H : ℝ) : Set UpperHalfPlane :=
  ⋃ q : CongruenceCoset N, q.out • modularCore H

theorem isCompact_congruenceCore {N : ℕ} (hN : 0 < N) (H : ℝ) : IsCompact (congruenceCore N H) := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact isCompact_iUnion (fun q : CongruenceCoset N => (isCompact_modularCore H).smul q.out)

def congruenceCuspTail (N : ℕ) (H : ℝ) : Set UpperHalfPlane :=
  ⋃ q : CongruenceCoset N, (q.out • highStrip H) ∪ ((q.out * leftStripShift) • highStrip H)

theorem congruenceDomain_subset_core_union_tail (N : ℕ) (H : ℝ) :
    congruenceDomain N ⊆ congruenceCore N H ∪ congruenceCuspTail N H := by
  intro z hz
  obtain ⟨q, w, hw, rfl⟩ := mem_iUnion.mp hz
  by_cases hwH : w.im ≤ H
  · exact Or.inl (mem_iUnion.mpr ⟨q, w, ⟨ModularGroup.fdo_subset_fd hw, hwH⟩, rfl⟩)
  · right
    apply mem_iUnion.mpr
    refine ⟨q, ?_⟩
    have htail := modular_tail_subset_two_strips H ⟨hw, (lt_of_not_ge hwH).le⟩
    rcases htail with htail | ⟨v, hv, hvw⟩
    · exact Or.inl ⟨w, htail, rfl⟩
    · refine Or.inr ⟨v, hv, ?_⟩
      change (q.out * leftStripShift) • v = q.out • w
      change leftStripShift • v = w at hvw
      rw [mul_smul, hvw]

/-- A common normalized width-one chart covers each original high strip at height `H/N`. -/
lemma highStrip_subset_widthDilation {N : ℕ} (hN : 0 < N) (H : ℝ) :
    highStrip H ⊆ widthDilation hN • highStrip (H / (N : ℝ)) := by
  intro z hz
  let w := (widthDilation hN)⁻¹ • z
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have he : widthDilation hN • w = z := smul_inv_smul _ _
  have hre : (N : ℝ) * w.re = z.re := by rw [← widthDilation_re hN w, he]
  have him : (N : ℝ) * w.im = z.im := by rw [← widthDilation_im hN w, he]
  refine ⟨w, ⟨⟨?_, ?_⟩, ?_⟩, he⟩
  · nlinarith [hz.1.1]
  · have hx : z.re < 1 := hz.1.2
    by_contra hh
    have hw1 : 1 ≤ w.re := le_of_not_gt hh
    have hm := mul_le_mul_of_nonneg_left hw1 hNR.le
    nlinarith
  · apply (div_le_iff₀ hNR).mpr
    rw [mul_comm, him]
    exact hz.2

end

end Erdos287.SpectralGap
