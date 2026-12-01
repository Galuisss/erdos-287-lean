import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.FiniteCauchy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem typeIIShared_weighted_norm_sq_le {ι : Type*} (S : Finset ι)
    (γ Z : ι → ℂ) {E : ℝ} (hZ : ∀ a ∈ S, ‖Z a‖ ^ 2 ≤ E) :
    ‖∑ a ∈ S, γ a * Z a‖ ^ 2 ≤ (∑ a ∈ S, ‖γ a‖) ^ 2 * E := by
  calc
    _ ≤ (∑ a ∈ S, ‖γ a‖) * ∑ a ∈ S, ‖γ a‖ * ‖Z a‖ ^ 2 :=
      finite_weighted_cauchy S γ Z
    _ ≤ (∑ a ∈ S, ‖γ a‖) * ((∑ a ∈ S, ‖γ a‖) * E) := by
      apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ ↦ norm_nonneg _)
      rw [sum_mul]
      exact sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hZ a ha) (norm_nonneg _)
    _ = _ := by ring

theorem typeIIShared_root_pair_norm_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (γ : ι → ℂ) (δ : κ → ℂ) (Z : ι → κ → ℂ) {E : ℝ}
    (hZ : ∀ a b, ‖Z a b‖ ^ 2 ≤ E) :
    ‖∑ a, ∑ b, (γ a * star (δ b)) * Z a b‖ ^ 2 ≤
      ((∑ a, ‖γ a‖) * (∑ b, ‖δ b‖)) ^ 2 * E := by
  have h := typeIIShared_weighted_norm_sq_le (univ ×ˢ univ)
    (fun p : ι × κ ↦ γ p.1 * star (δ p.2)) (fun p ↦ Z p.1 p.2)
    (fun p hp ↦ hZ p.1 p.2)
  simpa only [sum_product, norm_mul, norm_star, ← mul_sum, ← sum_mul] using h

end
end Erdos287.PairPrimeMoment
