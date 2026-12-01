import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.RootPairCount
import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualCarrierZero

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff sieveMarkedCoefficients actualPairCarrierRootWeight
  rootColumnCoefficient retainedRootWFWeight

theorem typeIIShared_product_congruence_transport {q q' c c' u m : ℕ}
    (hq : q = q') (hc : c = c') :
    ((u : ZMod q) * (m : ZMod q) = (c : ZMod q)) ↔
      ((u : ZMod q') * (m : ZMod q') = (c' : ZMod q')) := by
  subst q'
  subst c'
  rfl

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualPairCarrierRootWeight_norm_le_density (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i : ActualDensityRoot A e N S T short) :
    ‖actualPairCarrierRootWeight P hN f i‖ ≤ ‖actualDensityWeight hN f i‖ := by
  unfold actualPairCarrierRootWeight
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg (actualDensityWeight hN f i)

set_option maxHeartbeats 50000 in
theorem actualShared_label_root_count_le_columns (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (d₁ d₂ : ActualDensityLabel A e N S T short) (u m v : ℕ) (hm : 1 ≤ u * m) (hv : 1 ≤ u * v) :
    (∑ a : {a // a ∈ retainedAuxiliaryRoots A e d₁.val.1},
      ∑ b : {b // b ∈ retainedAuxiliaryRoots A e d₂.val.1},
        if (u : ZMod (actualDensityModulus ⟨d₁, a⟩)) * (m : ZMod (actualDensityModulus ⟨d₁, a⟩)) =
            (actualDensityResidue ⟨d₁, a⟩ : ZMod (actualDensityModulus ⟨d₁, a⟩)) ∧
          (u : ZMod (actualDensityModulus ⟨d₂, b⟩)) * (v : ZMod (actualDensityModulus ⟨d₂, b⟩)) =
            (actualDensityResidue ⟨d₂, b⟩ : ZMod (actualDensityModulus ⟨d₂, b⟩))
        then ‖actualPairCarrierRootWeight P hN f ⟨d₁, a⟩‖ *
          ‖actualPairCarrierRootWeight P hN f ⟨d₂, b⟩‖ else 0) ≤
      ‖rootColumnCoefficient A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f short u m d₁.val.1 d₁.val.2‖ *
      ‖rootColumnCoefficient A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f short u v d₂.val.1 d₂.val.2‖ := by
  have hg₁ := actualDensityLabel_good d₁
  have hg₂ := actualDensityLabel_good d₂
  letI : NeZero (d₁.val.2 * short) := ⟨hg₁.2.2.2.1.ne'⟩
  letI : NeZero (d₂.val.2 * short) := ⟨hg₂.2.2.2.1.ne'⟩
  have he := typeIIShared_root_pair_norm_eq_product_count A (preSieveCutoff sieveDimension) e
    (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f short u m v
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
    (q := actualDensityModulus ⟨d₁, a⟩)
    (q' := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * d₁.val.1 * (d₁.val.2 * short)))
    (c := actualDensityResidue ⟨d₁, a⟩)
    (c' := canonicalPrimeResidue A (preSieveCutoff sieveDimension) e d₁.val.1 (d₁.val.2 * short)
      a.val hg₁.2.1 hg₁.2.2.2.2.1) (u := u) (m := m) rfl rfl
  have hc₂ := typeIIShared_product_congruence_transport
    (q := actualDensityModulus ⟨d₂, b⟩)
    (q' := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * d₂.val.1 * (d₂.val.2 * short)))
    (c := actualDensityResidue ⟨d₂, b⟩)
    (c' := canonicalPrimeResidue A (preSieveCutoff sieveDimension) e d₂.val.1 (d₂.val.2 * short)
      b.val hg₂.2.1 hg₂.2.2.2.2.1) (u := u) (m := v) rfl rfl
  simp only [hc₁, hc₂]
  split_ifs
  · exact mul_le_mul (actualPairCarrierRootWeight_norm_le_density P hN f ⟨d₁, a⟩)
      (actualPairCarrierRootWeight_norm_le_density P hN f ⟨d₂, b⟩) (norm_nonneg _) (norm_nonneg _)
  · exact (le_refl (0 : ℝ))

end
end Erdos287.PairPrimeMoment
