module

public import Erdos287.SpectralGap.Hecke.Cover
public import Erdos287.MaassPoincare.CuspTransport.CoreCover

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare CuspNormalizer CuspTransport
open scoped MatrixGroups Pointwise

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma compact_positive_height_bounds {K : Set UpperHalfPlane} (hK : IsCompact K) :
    ∃ b B : ℝ, 0 < b ∧ ∀ z ∈ K, b ≤ z.im ∧ z.im ≤ B := by
  by_cases hne : K.Nonempty
  · obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hne UpperHalfPlane.continuous_im.continuousOn
    obtain ⟨B, hB⟩ := hK.bddAbove_image UpperHalfPlane.continuous_im.continuousOn
    exact ⟨u.im, B, u.im_pos, fun z hz => ⟨hmin hz, hB ⟨z, hz, rfl⟩⟩⟩
  · exact ⟨1, 1, by norm_num, fun z hz => False.elim (hne ⟨z, hz⟩)⟩

/-- A genuine compact support modulo a congruence action remains compact modulo every
positive finite congruence level. The proof uses the actual finite modular-cell quotient. -/
theorem heightCover_change_level {N M : ℕ} (hM : 0 < M) {F : UpperHalfPlane → ℂ}
    (hF : HasHeightCover N F) : HasHeightCover M F := by
  obtain ⟨a, A, ha, hcover⟩ := hF
  letI : NeZero M := ⟨hM.ne'⟩
  letI := Fintype.ofFinite (CongruenceCoset M)
  let K := ⋃ q : CongruenceCoset M, q.out • heightBox a A
  have hK : IsCompact K := isCompact_iUnion (fun q : CongruenceCoset M => (isCompact_heightBox ha A).smul q.out)
  obtain ⟨b, B, hb, hbounds⟩ := compact_positive_height_bounds hK
  refine ⟨b, B, hb, fun z hz => ?_⟩
  obtain ⟨δ, hδ⟩ := hcover z hz
  let w := δ.val • z
  let k : ℤ := -⌊w.re⌋
  let γ : SL(2, ℤ) := ModularGroup.T ^ k * δ.val
  have hγ : γ • z ∈ heightBox a A := by
    change (ModularGroup.T ^ k * δ.val) • z ∈ heightBox a A
    rw [mul_smul, UpperHalfPlane.modular_T_zpow_smul]
    change (k : ℝ) +ᵥ w ∈ heightBox a A
    change ((k : ℝ) +ᵥ w).re ∈ Icc (0 : ℝ) 1 ∧ ((k : ℝ) +ᵥ w).im ∈ Icc a A
    rw [UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im]
    refine ⟨⟨?_, ?_⟩, hδ⟩
    · dsimp only [k]
      rw [Int.cast_neg]
      linarith [Int.floor_le w.re]
    · dsimp only [k]
      rw [Int.cast_neg]
      linarith [Int.lt_floor_add_one w.re]
  let q : CongruenceCoset M := congruenceClass (effectiveProjection γ)⁻¹
  have hmem : q.out * effectiveProjection γ ∈ effectiveGamma0 M := by
    have hh := QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq q))
    have hi := (effectiveGamma0 M).inv_mem hh
    simpa only [q, mul_inv_rev, inv_inv] using hi
  let h : effectiveGamma0 M := ⟨q.out * effectiveProjection γ, hmem⟩
  obtain ⟨η, hη⟩ := gammaEffectiveProjection_surjective M h
  refine ⟨η, hbounds _ ?_⟩
  apply mem_iUnion.mpr
  refine ⟨q, γ • z, hγ, ?_⟩
  have he := congrArg (fun t : effectiveGamma0 M => t • z) hη
  simpa only [gammaEffectiveProjection_smul, h, Subgroup.mk_smul, mul_smul,
    effectiveProjection_smul] using he.symm

def identityNormalizer (N : ℕ) : Data 1 N :=
  { a := 1, b := 0, c := 0, d := 1, bezout := by simp }

lemma identityNormalizer_element (N : ℕ) : (identityNormalizer N).element zero_lt_one = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Data.element, Data.matrix, Data.integralMatrix, identityNormalizer]

lemma normalizer_core_heightCover {a b L : ℕ} (w : Data a b) (ha : 0 < a) (hb : 0 < b)
    (hL : a * b = L) (hLp : 0 < L) (x : (surfacePositiveCore hLp).FormCore) :
    HasHeightCover L (fun z => (FormJet.coreSmooth hLp x).val (w.element ha • z)) := by
  subst L
  exact CuspTransport.coreSmooth_hasHeightCover w ha hb x

lemma coreSmooth_heightCover {N : ℕ} (hN : 0 < N) (x : (surfacePositiveCore hN).FormCore) :
    HasHeightCover N (FormJet.coreSmooth hN x).val := by
  have hh := normalizer_core_heightCover (identityNormalizer N) zero_lt_one hN (Nat.one_mul N) hN x
  simpa only [identityNormalizer_element, one_smul] using hh

end

end Erdos287.SpectralGap.Hecke
