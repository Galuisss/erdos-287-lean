import Erdos287.RootDistributionReduction.UnitPairResidues

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local instance] lcmNeZero

theorem shortResidueProfile_norm_le (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) (x : ZMod q) :
    ‖shortResidueProfile V β q x‖ ≤ ∑ v ∈ V, ‖β v‖ := by
  classical
  unfold shortResidueProfile
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro v hv
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg (β v)

theorem unitShortMean_norm_le (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) [NeZero q] :
    ‖unitShortMean V β q‖ ≤ ∑ v ∈ V, ‖β v‖ := by
  classical
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hi : (q.totient : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr hφ
  rw [unitShortMean, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (q.totient : ℝ)⁻¹ * ∑ v ∈ V, ‖β v‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro v hv
      split_ifs
      · exact le_rfl
      · simpa only [norm_zero] using norm_nonneg (β v)
    _ ≤ _ := mul_le_of_le_one_left (sum_nonneg fun _ _ ↦ norm_nonneg _) hi

theorem unitCenteredShortProfile_norm_le (V : Finset ℕ) (β : ℕ → ℂ)
    (q : ℕ) [NeZero q] (x : ZMod q) :
    ‖unitCenteredShortProfile V β q x‖ ≤ 2 * ∑ v ∈ V, ‖β v‖ := by
  classical
  rw [unitCenteredShortProfile]
  split_ifs
  · exact (norm_sub_le _ _).trans ((add_le_add (shortResidueProfile_norm_le V β q x)
      (unitShortMean_norm_le V β q)).trans_eq (by ring))
  · rw [norm_zero]
    positivity

theorem unitShortColumn_norm_le (V : Finset ℕ) (β : ℕ → ℂ) (q c u : ℕ) [NeZero q]
    (hc : c.Coprime q) : ‖unitShortColumn V β q c u‖ ≤ 2 * ∑ v ∈ V, ‖β v‖ := by
  classical
  rw [unitShortColumn_eq_profile _ _ _ _ _ hc]
  split_ifs
  · exact unitCenteredShortProfile_norm_le _ _ _ _
  · rw [norm_zero]
    positivity

theorem unitPairResidueWeight_mass (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    (∑ z : ZMod (Nat.lcm q₁ q₂), ‖unitPairResidueWeight q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ z‖) ≤
      4 * (Nat.lcm q₁ q₂ : ℝ) * (∑ v ∈ V₁, ‖β₁ v‖) * ∑ v ∈ V₂, ‖β₂ v‖ := by
  calc
    _ ≤ ∑ _z : ZMod (Nat.lcm q₁ q₂),
        (2 * ∑ v ∈ V₁, ‖β₁ v‖) * (2 * ∑ v ∈ V₂, ‖β₂ v‖) := by
      apply sum_le_sum
      intro z hz
      rw [unitPairResidueWeight, norm_mul, norm_star]
      exact mul_le_mul (unitShortColumn_norm_le _ _ _ _ _ hc₁)
        (unitShortColumn_norm_le _ _ _ _ _ hc₂) (norm_nonneg _) (by positivity)
    _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; ring

theorem unitCompletedRootPair_norm_le (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (h : ℤ) :
    ‖unitCompletedRootPair q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h‖ ≤
      4 * (Nat.lcm q₁ q₂ : ℝ) * (∑ v ∈ V₁, ‖β₁ v‖) * ∑ v ∈ V₂, ‖β₂ v‖ := by
  rw [← unitPairResidueWeight_phase _ _ _ _ hc₁ hc₂]
  apply (norm_sum_le _ _).trans
  simpa only [norm_mul, Kloosterman.stdAddChar_norm, one_mul] using
    unitPairResidueWeight_mass q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂

end

end Erdos287.PairPrimeMoment
