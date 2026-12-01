module

public import Erdos287.SpectralGap.CompactOrbitSeeds

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

def coordinateBox (A b B : ℝ) : Set UpperHalfPlane :=
  {z | z.re ∈ Icc (-A) A ∧ z.im ∈ Icc b B}

lemma isCompact_coordinateBox (A : ℝ) {b : ℝ} (hb : 0 < b) (B : ℝ) :
    IsCompact (coordinateBox A b B) := by
  have he : ((↑) : UpperHalfPlane → ℂ) '' coordinateBox A b B =
      Icc (-A) A ×ℂ Icc b B := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨⟨z, hb.trans_le hz.2.1⟩, hz, rfl⟩
  apply UpperHalfPlane.isEmbedding_coe.isCompact_iff.mpr
  rw [he]
  exact isCompact_Icc.reProdIm isCompact_Icc

lemma hasCompactSupport_of_coordinateBox {F : UpperHalfPlane → ℂ} {A b B : ℝ} (hb : 0 < b)
    (hx : ∀ z, F z ≠ 0 → |z.re| ≤ A)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) : HasCompactSupport F := by
  have hK := isCompact_coordinateBox A hb B
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal
  · intro z hz
    exact ⟨abs_le.mp (hx z hz), hcut z hz⟩
  · exact hK.isClosed

/-- Absolute unfolding of the full actual congruence-group orbit of every integrable function. -/
theorem integral_fullOrbit {N : ℕ} {F : UpperHalfPlane → ℂ} (hF : Integrable F) :
    (∫ z in congruenceDomain N, ∑' h : effectiveGamma0 N, F (h • z)) = ∫ z, F z := by
  have hmeas (h : effectiveGamma0 N) : AEStronglyMeasurable (fun z => F (h • z))
      (volume.restrict (congruenceDomain N)) :=
    (hF.aestronglyMeasurable.comp_measurePreserving (measurePreserving_smul h volume)).restrict
  have he := (isFundamentalDomain_congruenceDomain N).lintegral_eq_tsum'' (fun z => ‖F z‖ₑ)
  have hfinite : (∑' h : effectiveGamma0 N, ∫⁻ z in congruenceDomain N, ‖F (h • z)‖ₑ) ≠ ⊤ := by
    rw [← he]
    exact hF.2.ne
  rw [integral_tsum hmeas hfinite]
  exact ((isFundamentalDomain_congruenceDomain N).integral_eq_tsum'' F hF).symm

/-- A concrete smooth compact-box orbit seed unfolds against every actual continuous
automorphic function on the original surface. -/
theorem integral_compactOrbit_mul {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) {A b B : ℝ} (hb : 0 < b)
    (hx : ∀ z, F z ≠ 0 → |z.re| ≤ A)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    {G : UpperHalfPlane → ℂ} (hG : Continuous G)
    (hinv : ∀ (h : effectiveGamma0 N) z, G (h • z) = G z) :
    (∫ z in congruenceDomain N, (compactOrbitSmooth hN hF hb hx hcut).val z * G z) =
      ∫ z, F z * G z := by
  have hc := hasCompactSupport_of_coordinateBox hb hx hcut
  have hi : Integrable (fun z => F z * G z) :=
    (hF.continuous.mul hG).integrable_of_hasCompactSupport hc.mul_right
  apply Eq.trans _ (integral_fullOrbit (N := N) hi)
  apply integral_congr_ae
  filter_upwards [] with z
  rw [compactOrbitSmooth_eq_fullOrbit, ← tsum_mul_right]
  apply tsum_congr
  intro h
  rw [hinv]

end

end Erdos287.SpectralGap
