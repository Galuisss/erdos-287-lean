module

public import Erdos287.SpectralGap.BoxCoordinates
public import Erdos287.SpectralGap.CongruenceTrace

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped Pointwise MatrixGroups ENNReal

noncomputable section

def integerShift (j : ℤ) : effectiveModular := effectiveProjection (ModularGroup.T ^ j)

/-- Every actual compact upper-half-plane set is covered by finitely many integral translates of
one genuine positive-height cusp rectangle. -/
theorem compact_subset_finite_cuspBoxes {K : Set UpperHalfPlane} (hK : IsCompact K) :
    ∃ b B : ℝ, ∃ hb : 0 < b, b < B ∧ ∃ J : Finset ℤ,
      K ⊆ ⋃ j : J, integerShift j • cuspBox b B := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 2, by norm_num, by norm_num, ∅, empty_subset _⟩
  obtain ⟨u, hu, humin⟩ := hK.exists_isMinOn hne UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨v, hv, hvmax⟩ := hK.exists_isMaxOn hne UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨a, ha, hamin⟩ := hK.exists_isMinOn hne UpperHalfPlane.continuous_re.continuousOn
  obtain ⟨A, hA, hAmax⟩ := hK.exists_isMaxOn hne UpperHalfPlane.continuous_re.continuousOn
  let b := u.im / 2
  let B := v.im + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hbB : b < B := by
    have hh := humin hv
    change u.im ≤ v.im at hh
    dsimp only [b, B]
    linarith [u.im_pos]
  let J : Finset ℤ := Finset.Icc (Int.floor a.re) (Int.floor A.re)
  refine ⟨b, B, hb, hbB, J, ?_⟩
  intro z hz
  let j := Int.floor z.re
  have hj : j ∈ J := by
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono (hamin hz), Int.floor_mono (hAmax hz)⟩
  let w := (-(j : ℝ)) +ᵥ z
  have hw : w ∈ cuspBox b B := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · change 0 ≤ -(j : ℝ) + z.re
      have hh := Int.floor_le z.re
      dsimp only [j]
      linarith
    · change -(j : ℝ) + z.re < 1
      have hh := Int.lt_floor_add_one z.re
      dsimp only [j]
      linarith
    · change b ≤ w.im
      rw [UpperHalfPlane.vadd_im]
      have hh := humin hz
      change u.im ≤ z.im at hh
      dsimp only [b]
      linarith [u.im_pos]
    · change w.im ≤ B
      rw [UpperHalfPlane.vadd_im]
      have hh := hvmax hz
      change z.im ≤ v.im at hh
      dsimp only [B]
      linarith
  refine mem_iUnion.mpr ⟨⟨j, hj⟩, w, hw, ?_⟩
  change integerShift j • w = z
  rw [integerShift, effectiveProjection_smul, UpperHalfPlane.modular_T_zpow_smul]
  apply UpperHalfPlane.ext
  simp [w, UpperHalfPlane.coe_vadd]

theorem periodic_lintegral_compact_le {F : UpperHalfPlane → ℝ≥0∞}
    (hper : ∀ j : ℤ, ∀ z, F ((j : ℝ) +ᵥ z) = F z)
    {K : Set UpperHalfPlane} {b B : ℝ} (J : Finset ℤ)
    (hcover : K ⊆ ⋃ j : J, integerShift j • cuspBox b B) :
    (∫⁻ z in K, F z) ≤ (J.card : ℝ≥0∞) * ∫⁻ z in cuspBox b B, F z := by
  apply (lintegral_mono_set hcover).trans
  apply (lintegral_iUnion_le _ _).trans
  have he (j : J) : (∫⁻ z in integerShift j • cuspBox b B, F z) = ∫⁻ z in cuspBox b B, F z := by
    have hh := (effective_measurePreserving (integerShift j)).setLIntegral_comp_emb
      (measurableEmbedding_const_smul _) F (cuspBox b B)
    rw [Set.image_smul] at hh
    rw [← hh]
    apply lintegral_congr
    intro z
    rw [integerShift, effectiveProjection_smul, UpperHalfPlane.modular_T_zpow_smul, hper]
  simp_rw [he]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

end

end Erdos287.SpectralGap
