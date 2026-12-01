import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Deletion.Coefficients
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.ActualRootCount

namespace Erdos287.ClassicalDI.SharedShort.Deletion
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean Generic
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualPairCarrierRootWeight_norm_le_density (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i : Dispersion.ActualDensityRoot A e N S T short) :
    ‖SharedShort.actualPairCarrierRootWeight P hN f i‖ ≤ ‖Dispersion.actualDensityWeight hN f i‖ := by
  unfold SharedShort.actualPairCarrierRootWeight
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg (Dispersion.actualDensityWeight hN f i)

set_option maxHeartbeats 50000 in
theorem actualShared_label_root_count_le_columns (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (d₁ d₂ : Dispersion.ActualDensityLabel A e N S T short) (u m v : ℕ) (hm : 1 ≤ u * m) (hv : 1 ≤ u * v) :
    (∑ a : {a // a ∈ retainedAuxiliaryRoots A e d₁.val.1},
      ∑ b : {b // b ∈ retainedAuxiliaryRoots A e d₂.val.1},
        if (u : ZMod (Dispersion.actualDensityModulus ⟨d₁, a⟩)) * (m : ZMod (Dispersion.actualDensityModulus ⟨d₁, a⟩)) =
            (Dispersion.actualDensityResidue ⟨d₁, a⟩ : ZMod (Dispersion.actualDensityModulus ⟨d₁, a⟩)) ∧
          (u : ZMod (Dispersion.actualDensityModulus ⟨d₂, b⟩)) * (v : ZMod (Dispersion.actualDensityModulus ⟨d₂, b⟩)) =
            (Dispersion.actualDensityResidue ⟨d₂, b⟩ : ZMod (Dispersion.actualDensityModulus ⟨d₂, b⟩))
        then ‖SharedShort.actualPairCarrierRootWeight P hN f ⟨d₁, a⟩‖ *
          ‖SharedShort.actualPairCarrierRootWeight P hN f ⟨d₂, b⟩‖ else 0) ≤
      ‖rootColumnCoefficient A SieveModel.preCutoff e
        (SieveModel.markedCoefficients e N (Generic.one_lt_of_M26_quarter_le hN)) f short u m d₁.val.1 d₁.val.2‖ *
      ‖rootColumnCoefficient A SieveModel.preCutoff e
        (SieveModel.markedCoefficients e N (Generic.one_lt_of_M26_quarter_le hN)) f short u v d₂.val.1 d₂.val.2‖ := by
  have hg₁ := Dispersion.actualDensityLabel_good d₁
  have hg₂ := Dispersion.actualDensityLabel_good d₂
  letI : NeZero (d₁.val.2 * short) := ⟨hg₁.2.2.2.1.ne'⟩
  letI : NeZero (d₂.val.2 * short) := ⟨hg₂.2.2.2.1.ne'⟩
  have he := typeIIShared_root_pair_norm_eq_product_count A SieveModel.preCutoff e
    (SieveModel.markedCoefficients e N (Generic.one_lt_of_M26_quarter_le hN)) f short u m v
    d₁.val.1 d₁.val.2 d₂.val.1 d₂.val.2 hm hv hg₁.2.1 (Nat.pos_of_ne_zero hg₁.1.ne_zero)
    hg₂.2.1 (Nat.pos_of_ne_zero hg₂.1.ne_zero) hg₁.2.2.2.2.1 hg₂.2.2.2.2.1
    hg₁.2.2.2.2.2 hg₂.2.2.2.2.2
  dsimp only at he
  rw [finset_pair_sum_eq_subtype_sum] at he
  simp only [norm_mul, norm_star] at he
  apply le_trans _ he.le
  apply sum_le_sum
  intro a ha
  apply sum_le_sum
  intro b hb
  have hc₁ := typeIIShared_product_congruence_transport
    (q := Dispersion.actualDensityModulus ⟨d₁, a⟩)
    (q' := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus SieveModel.preCutoff A.modulus * d₁.val.1 * (d₁.val.2 * short)))
    (c := Dispersion.actualDensityResidue ⟨d₁, a⟩)
    (c' := canonicalPrimeResidue A SieveModel.preCutoff e d₁.val.1 (d₁.val.2 * short)
      a.val hg₁.2.1 hg₁.2.2.2.2.1) (u := u) (m := m) rfl rfl
  have hc₂ := typeIIShared_product_congruence_transport
    (q := Dispersion.actualDensityModulus ⟨d₂, b⟩)
    (q' := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus SieveModel.preCutoff A.modulus * d₂.val.1 * (d₂.val.2 * short)))
    (c := Dispersion.actualDensityResidue ⟨d₂, b⟩)
    (c' := canonicalPrimeResidue A SieveModel.preCutoff e d₂.val.1 (d₂.val.2 * short)
      b.val hg₂.2.1 hg₂.2.2.2.2.1) (u := u) (m := v) rfl rfl
  simp only [hc₁, hc₂]
  split_ifs
  · exact mul_le_mul (actualPairCarrierRootWeight_norm_le_density P hN f ⟨d₁, a⟩)
      (actualPairCarrierRootWeight_norm_le_density P hN f ⟨d₂, b⟩) (norm_nonneg _) (norm_nonneg _)
  · exact (le_refl (0 : ℝ))


end
end Erdos287.ClassicalDI.SharedShort.Deletion
