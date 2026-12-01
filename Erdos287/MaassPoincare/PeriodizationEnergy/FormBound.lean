module

public import Erdos287.MaassPoincare.PeriodizationEnergy.Domain
public import Erdos287.MaassPoincare.FormJet.Core

@[expose] public section

namespace Erdos287.MaassPoincare.PeriodizationEnergy

open MeasureTheory Set

noncomputable section

lemma norm_smoothEmbedding_sub_sq {N : ℕ} (F G : smoothL2Domain N) :
    ‖smoothL2Embedding N F - smoothL2Embedding N G‖ ^ 2 =
      ∫ z in congruenceDomain N, ‖F.val z - G.val z‖ ^ 2 := by
  rw [← map_sub, norm_sq_eq_re_inner (𝕜 := ℂ), smoothL2Embedding_inner]
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [integral_complex_ofReal]
  change (↑(∫ z in congruenceDomain N, ‖(F - G).val z‖ ^ 2) : ℂ).re = _
  rw [Complex.ofReal_re]
  rfl

/-- The true quotient `L²` plus Dirichlet form distance of smooth surface functions. -/
def surfaceFormError {N : ℕ} (F G : smoothL2Domain N) : ℝ :=
  ‖smoothL2Embedding N F - smoothL2Embedding N G‖ ^ 2 +
    ∫ z in congruenceDomain N, energy (F - G).val z

lemma surfaceFormError_smoothPeriodization_le {N : ℕ} (hN : 0 < N) {F G : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hG : CoordinateSmooth G)
    (hFp : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    (hGp : ∀ k : ℤ, ∀ z, G ((k : ℝ) +ᵥ z) = G z)
    {b B : ℝ} (hb : 0 < b)
    (hFc : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    (hGc : ∀ z, G z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    surfaceFormError (smoothPeriodization hN hF hFp hb hFc) (smoothPeriodization hN hG hGp hb hGc) ≤
      (1 + Real.pi / ((N : ℝ) * b)) * StripEnergyDensity.stripFormError F G := by
  have hFi : ∀ (h : effectiveInfinity N) z, F (h • z) = F z := by
    intro h z
    obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation h
    rw [hk, hFp]
  have hGi : ∀ (h : effectiveInfinity N) z, G (h • z) = G z := by
    intro h z
    obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation h
    rw [hk, hGp]
  have hL := periodization_difference_integral_norm_sq_le hN hF.continuous hG.continuous hFi hGi hb hFc hGc
    (periodization_memLp hN hF hFp hb hFc) (periodization_memLp hN hG hGp hb hGc)
  have hD : CoordinateSmooth (F - G) := fun z => (hF z).sub (hG z)
  have hDp : ∀ k : ℤ, ∀ z, (F - G) ((k : ℝ) +ᵥ z) = (F - G) z := by
    intro k z
    simp only [Pi.sub_apply, hFp, hGp]
  have hDc : ∀ z, (F - G) z ≠ 0 → b ≤ z.im ∧ z.im ≤ B := by
    intro z hz
    by_cases hFz : F z = 0
    · exact hGc z (by simpa only [Pi.sub_apply, hFz, zero_sub, neg_ne_zero] using hz)
    · exact hFc z hFz
  have hE := (energy_periodization_integrable_and_integral_le hN hD hDp hb hDc).2
  have heq := periodization_sub hN F G hb (fun z hz => (hFc z hz).1) (fun z hz => (hGc z hz).1)
  rw [heq] at hE
  change (∫ z in congruenceDomain N, energy ((smoothPeriodization hN hF hFp hb hFc -
    smoothPeriodization hN hG hGp hb hGc).val) z) ≤ _ at hE
  rw [surfaceFormError, norm_smoothEmbedding_sub_sq]
  change (∫ z in congruenceDomain N, ‖PoincareBound.periodization N F z - PoincareBound.periodization N G z‖ ^ 2) +
    (∫ z in congruenceDomain N, energy (PoincareBound.periodization N F - PoincareBound.periodization N G) z) ≤ _
  calc
    _ ≤ (1 + Real.pi / ((N : ℝ) * b)) * (∫ z in standardStrip, ‖F z - G z‖ ^ 2) +
      (1 + Real.pi / ((N : ℝ) * b)) * ∫ z in standardStrip, energy (F - G) z := add_le_add hL hE
    _ = _ := by rw [StripEnergyDensity.stripFormError]; simp only [energy]; ring

end

end Erdos287.MaassPoincare.PeriodizationEnergy
