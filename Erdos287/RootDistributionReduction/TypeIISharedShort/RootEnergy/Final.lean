import Erdos287.RootDistributionReduction.TypeIISharedShort.RootEnergy.LabelMass
import Erdos287.RootDistributionReduction.TypeIISharedShort.RootEnergy.WeightedCauchy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 actualDensityLabels retainedAuxiliaryRoots

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {short : ℕ}

theorem actualShared_label_root_pair_energy_M26
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ r, ‖g r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hAux : Aux ⊆ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (hWF : WF ⊆ typeIWFCarrier N) (l z : ActualDensityLabel A e N Aux WF short)
    (Z : {a : ℕ // a ∈ retainedAuxiliaryRoots A e l.val.1} →
      {a : ℕ // a ∈ retainedAuxiliaryRoots A e z.val.1} → ℂ)
    {E : ℝ} (hE : 0 ≤ E) (hZ : ∀ a b, ‖Z a b‖ ^ 2 ≤ E) :
    ‖∑ a, ∑ b,
      (actualDensityWeight hN f ⟨l, a⟩ * star (actualDensityWeight hN g ⟨z, b⟩)) * Z a b‖ ^ 2 ≤
      N ^ (8 * DITail.omega) * E := by
  let γ := fun a : {a : ℕ // a ∈ retainedAuxiliaryRoots A e l.val.1} ↦ actualDensityWeight hN f ⟨l, a⟩
  let δ := fun b : {a : ℕ // a ∈ retainedAuxiliaryRoots A e z.val.1} ↦ actualDensityWeight hN g ⟨z, b⟩
  have hl : (∑ a, ‖γ a‖) ≤ N ^ (2 * DITail.omega) :=
    actualShared_label_root_mass_M26 hN f hf hAux hWF l
  have hz : (∑ b, ‖δ b‖) ≤ N ^ (2 * DITail.omega) :=
    actualShared_label_root_mass_M26 hN g hg hAux hWF z
  have hm : (∑ a, ‖γ a‖) * (∑ b, ‖δ b‖) ≤ N ^ (4 * DITail.omega) := by
    apply (mul_le_mul hl hz (sum_nonneg fun _ _ ↦ norm_nonneg _) (Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _)).trans_eq
    rw [← Real.rpow_add (pos_of_M26_quarter_le hN)]
    congr 1
    ring
  have hp := pow_le_pow_left₀
    (mul_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg (γ _)) (sum_nonneg fun _ _ ↦ norm_nonneg (δ _))) hm 2
  have he : (N ^ (4 * DITail.omega)) ^ (2 : ℕ) = N ^ (8 * DITail.omega) := by
    rw [← Real.rpow_mul_natCast (pos_of_M26_quarter_le hN).le]
    congr 1
    norm_num
    <;> ring
  rw [he] at hp
  exact (typeIIShared_root_pair_norm_sq_le γ δ Z hZ).trans (mul_le_mul_of_nonneg_right hp hE)

end
end Erdos287.PairPrimeMoment
