import Erdos287.ClassicalDI.TypeI.Smoothing.PrefixBounds
import Erdos287.ClassicalDI.TypeI.Smoothing.Coprime.DensityBudget

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open scoped SchwartzMap

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

theorem actualFirstRamanujan_joint_split_density_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N H : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y : ℕ) (hM : 2 ≤ M) (hY : 0 < Y)
    (j i : ℕ) (hR : ((2 * M - 1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (X Z : ℝ) (v : ℕ)
    (hMv : M * v ≤ Y) (f : ArithmeticFunction ℂ) (short aux r : ℕ)
    (hQ : (firstLabelModulus A e short aux r : ℝ) ≤ N ^ (3 : ℕ)) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    let ψ := typeIJointSchwartz DICutoff.order
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := M) (by omega)) (typeILongWidth N Y)
      j i (M - 1) (2 * M - 1) (by omega) X Z v
    ‖actualFirstRamanujan A e N hN1 f ψ H short aux r v‖ ≤
      N ^ (30 * typeISmoothingExponent + 20 * DITail.omega) * actualSplitRootDensityMass A e N hN1 f short aux r := by
  classical
  intro hN1 ψ
  unfold actualFirstRamanujan actualFirstLabelFunctional actualSplitRootDensityMass
  by_cases h : Dispersion.poissonLabelGood A e N short aux r
  · simp only [dite_eq_left h]
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (firstLabelModulus A e short aux r) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    have hb := unitRamanujanSchwartzFrequency_joint_sum_M26 (Threshold.legacy_quarter_le hN)
      M Y hM hY j i hR X Z v (firstLabelModulus A e short aux r) (by exact_mod_cast hMv) hQ H
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ a ∈ retainedAuxiliaryRoots A e aux,
          ‖retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN1) f aux r h.2.1 a‖ *
            (N ^ (30 * typeISmoothingExponent + 20 * DITail.omega) /
              (firstLabelModulus A e short aux r).totient) := by
        apply sum_le_sum
        intro a ha
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = _ := by rw [← sum_mul]; ring
  · simp only [dite_eq_right h, norm_zero, mul_zero, le_refl]

theorem prefixSplitRootDensityMass_sum_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (P : Finset (ℕ × ℕ)) (T S : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (hTS : ((T * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ l ∈ firstPrefixLabels e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) P T S,
      actualSplitRootDensityMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f l.1 l.2.1 l.2.2) ≤
        N ^ (6 / (10 : ℝ) ^ 18) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hR := positive_label_reciprocal_sum_M26 (Threshold.legacy_quarter_le hN) (Icc 1 T)
    (fun r hr => ⟨(mem_Icc.mp hr).1, (show (r : ℝ) ≤ T by exact_mod_cast (mem_Icc.mp hr).2).trans hT⟩)
  have hS' := positive_label_reciprocal_sum_M26 (Threshold.legacy_quarter_le hN) (Icc 1 S)
    (fun s hs => ⟨(mem_Icc.mp hs).1, (show (s : ℝ) ≤ S by exact_mod_cast (mem_Icc.mp hs).2).trans hS⟩)
  have hA := actual_auxiliary_inv_totient_sum_M0 e hN
  calc
    _ ≤ ∑ l ∈ firstPrefixLabels e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) P T S,
        N ^ (3 / (10 : ℝ) ^ 18) * (l.2.2 : ℝ)⁻¹ * (l.1 : ℝ)⁻¹ * (l.2.1.totient : ℝ)⁻¹ := by
      apply sum_le_sum
      intro l hl
      have hd := prefixLabel_data e N _ P T S hl
      exact actualSplitRootDensityMass_bound_M0 A e hN f hf l.1 l.2.1 l.2.2 (mem_Icc.mp hd.1).1
        (retainedLabelCarrier_bounds e _ hd.2.1).1 (mem_Icc.mp hd.2.2.1).1
        ((show (l.2.2 : ℝ) ≤ T by exact_mod_cast (mem_Icc.mp hd.2.2.1).2).trans hT)
        ((show ((l.2.2 * l.1 : ℕ) : ℝ) ≤ (T * S : ℕ) by exact_mod_cast (Nat.mul_le_mul (mem_Icc.mp hd.2.2.1).2 (mem_Icc.mp hd.1).2)).trans hTS)
    _ ≤ ∑ l ∈ (Icc 1 S) ×ˢ
        (retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support ×ˢ Icc 1 T),
        N ^ (3 / (10 : ℝ) ^ 18) * (l.2.2 : ℝ)⁻¹ * (l.1 : ℝ)⁻¹ * (l.2.1.totient : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = N ^ (3 / (10 : ℝ) ^ 18) * (∑ r ∈ Icc 1 T, (r : ℝ)⁻¹) *
        (∑ s ∈ Icc 1 S, (s : ℝ)⁻¹) *
        (∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support,
          (aux.totient : ℝ)⁻¹) := by
      simp only [sum_product, mul_sum, sum_mul]
      exact sum_comm
    _ ≤ N ^ (3 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) := by gcongr
    _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring

theorem prefixRamanujan_label_sum_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (P : Finset (ℕ × ℕ)) (T S K D M Y : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (hTS : ((T * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (hM : 2 ≤ M) (hY : 0 < Y)
    (j i : ℕ) (hR : ((2 * M - 1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (X Z : ℝ) (v : ℕ) (hMv : M * v ≤ Y)
    (H : FirstLabel → ℝ)
    (hQ : ∀ l ∈ firstPrefixLabels e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) P T S,
      (firstLabelModulus A e l.1 l.2.1 l.2.2 : ℝ) ≤ N ^ (3 : ℕ)) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    let ψ := typeIJointSchwartz DICutoff.order
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := M) (by omega)) (typeILongWidth N Y)
      j i (M - 1) (2 * M - 1) (by omega) X Z v
    ‖∑ l ∈ firstPrefixLabels e N hN1 P T S, firstPrefixWeight g K D l *
      actualFirstRamanujan A e N hN1 f ψ (H l) l.1 l.2.1 l.2.2 v‖ ≤
        N ^ (30 * typeISmoothingExponent + 28 * DITail.omega) := by
  intro hN1 ψ
  have hN0 := Threshold.pos_of_quarter_le hN
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ l ∈ firstPrefixLabels e N hN1 P T S,
        N ^ (2 / (10 : ℝ) ^ 18) *
          (N ^ (30 * typeISmoothingExponent + 20 * DITail.omega) * actualSplitRootDensityMass A e N hN1 f l.1 l.2.1 l.2.2) := by
      apply sum_le_sum
      intro l hl
      rw [norm_mul]
      exact mul_le_mul (firstPrefixWeight_bound_M0 e hN g hg P T S K D hT hS hl)
        (actualFirstRamanujan_joint_split_density_M0 A e hN M Y hM hY j i hR X Z v hMv f l.1 l.2.1 l.2.2 (hQ l hl))
        (norm_nonneg _) (by positivity)
    _ = (N ^ (2 / (10 : ℝ) ^ 18) * N ^ (30 * typeISmoothingExponent + 20 * DITail.omega)) *
        ∑ l ∈ firstPrefixLabels e N hN1 P T S, actualSplitRootDensityMass A e N hN1 f l.1 l.2.1 l.2.2 := by
      rw [mul_sum]; apply sum_congr rfl; intro l hl; ring
    _ ≤ (N ^ (2 / (10 : ℝ) ^ 18) * N ^ (30 * typeISmoothingExponent + 20 * DITail.omega)) * N ^ (6 / (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_left (prefixSplitRootDensityMass_sum_M0 A e hN f hf P T S hT hS hTS) (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; norm_num [DITail.omega]; ring

end
end Erdos287.ClassicalDI.TypeI
