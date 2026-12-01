import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.RootFamily
import Erdos287.RootDistributionReduction.TypeIISharedShort.RootEnergy.Final

namespace Erdos287.ClassicalDI.SharedShort.Native
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {short : ℕ}

theorem actualShared_label_root_mass_M0
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (_hAux : Aux ⊆ retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hWF : WF ⊆ typeIWFCarrier N) (l : Dispersion.ActualDensityLabel A e N Aux WF short) :
    (∑ a : {a // a ∈ retainedAuxiliaryRoots A e l.val.1},
      ‖Dispersion.actualDensityWeight hN f ⟨l, a⟩‖) ≤ N ^ (2 * DITail.omega) := by
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hr := (mem_product.mp (mem_filter.mp l.property).1).2
  have hcap := (typeIWFCarrier_bounds (Threshold.pos_of_quarter_le hN) (hWF hr)).2
  have hcap3 : (l.val.2 : ℝ) ≤ N ^ (3 : ℕ) := hcap.trans
    ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (27 / 50 : ℝ) ≤ 3)).trans_eq
      (Real.rpow_natCast N 3))
  exact actualDensityWeight_root_l1 hN f hf l hcap3

theorem actualShared_label_root_pair_energy_M0
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ r, ‖g r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hAux : Aux ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hWF : WF ⊆ typeIWFCarrier N) (l z : Dispersion.ActualDensityLabel A e N Aux WF short)
    (Z : {a : ℕ // a ∈ retainedAuxiliaryRoots A e l.val.1} →
      {a : ℕ // a ∈ retainedAuxiliaryRoots A e z.val.1} → ℂ)
    {E : ℝ} (hE : 0 ≤ E) (hZ : ∀ a b, ‖Z a b‖ ^ 2 ≤ E) :
    ‖∑ a, ∑ b,
      (Dispersion.actualDensityWeight hN f ⟨l, a⟩ * star (Dispersion.actualDensityWeight hN g ⟨z, b⟩)) * Z a b‖ ^ 2 ≤
      N ^ (8 * DITail.omega) * E := by
  let γ := fun a : {a : ℕ // a ∈ retainedAuxiliaryRoots A e l.val.1} ↦ Dispersion.actualDensityWeight hN f ⟨l, a⟩
  let δ := fun b : {a : ℕ // a ∈ retainedAuxiliaryRoots A e z.val.1} ↦ Dispersion.actualDensityWeight hN g ⟨z, b⟩
  have hl : (∑ a, ‖γ a‖) ≤ N ^ (2 * DITail.omega) :=
    actualShared_label_root_mass_M0 hN f hf hAux hWF l
  have hz : (∑ b, ‖δ b‖) ≤ N ^ (2 * DITail.omega) :=
    actualShared_label_root_mass_M0 hN g hg hAux hWF z
  have hm : (∑ a, ‖γ a‖) * (∑ b, ‖δ b‖) ≤ N ^ (4 * DITail.omega) := by
    apply (mul_le_mul hl hz (sum_nonneg fun _ _ ↦ norm_nonneg _) (Real.rpow_nonneg (Threshold.pos_of_quarter_le hN).le _)).trans_eq
    rw [← Real.rpow_add (Threshold.pos_of_quarter_le hN)]
    congr 1
    ring
  have hp := pow_le_pow_left₀
    (mul_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg (γ _)) (sum_nonneg fun _ _ ↦ norm_nonneg (δ _))) hm 2
  have he : (N ^ (4 * DITail.omega)) ^ (2 : ℕ) = N ^ (8 * DITail.omega) := by
    rw [← Real.rpow_mul_natCast (Threshold.pos_of_quarter_le hN).le]
    congr 1
    norm_num
    <;> ring
  rw [he] at hp
  exact (typeIIShared_root_pair_norm_sq_le γ δ Z hZ).trans (mul_le_mul_of_nonneg_right hp hE)



end
end Erdos287.ClassicalDI.SharedShort.Native
