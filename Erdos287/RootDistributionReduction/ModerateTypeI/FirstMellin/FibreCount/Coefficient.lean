import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Dyadic

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def typeIFirstNativeSubB (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (S : Finset TypeIFirstPair) (A : ℤ) (k : ℕ × ℤ) : ℂ :=
  ∑ p ∈ typeIFirstSubfibre S d A k,
    typeIFirstMellinColumn f d R₀ H₀ ξ p.1.1 p.1.2 *
      star (typeIFirstMellinColumn f d R₀ H₀ ξ p.2.1 p.2.2)

def typeIFirstCoefficientEnergy (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (S : Finset TypeIFirstPair) (A : ℤ) : ℝ :=
  ∑ k ∈ S.image (typeIFirstNativeKey d A), ‖typeIFirstNativeSubB f d R₀ H₀ ξ S A k‖ ^ 2

theorem typeIFirstNativeSubB_native (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (a b : ZMod F) (A : ℤ) (v : ℕ) (w : ℤ) :
    typeIFirstNativeSubB f d R₀ H₀ ξ
      (typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b) A (v, w) =
        typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v w := by
  rw [typeIFirstNativeSubB, typeIFirstSubfibre_native]
  rfl

theorem typeIFirstSubfibre_offDiagonal (S : Finset TypeIFirstPair) (d : ℕ) (A : ℤ)
    (v : ℕ) (w : ℤ) (hw : w ≠ 0) :
    typeIFirstSubfibre (typeIFirstOffDiagonal S A) d A (v, w) =
      typeIFirstSubfibre S d A (v, w) := by
  classical
  ext p
  simp only [typeIFirstSubfibre, typeIFirstOffDiagonal, mem_filter]
  constructor
  · exact fun h ↦ ⟨h.1.1, h.2⟩
  · rintro ⟨hp, hk⟩
    have hh := congrArg Prod.snd hk
    change typeIFirstNativeFrequency A p = w at hh
    exact ⟨⟨hp, hh.symm ▸ hw⟩, hk⟩

theorem typeIFirstNativeSubB_offDiagonal (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ ξ : ℝ) (S : Finset TypeIFirstPair) (A : ℤ) (v : ℕ) (w : ℤ) (hw : w ≠ 0) :
    typeIFirstNativeSubB f d R₀ H₀ ξ (typeIFirstOffDiagonal S A) A (v, w) =
      typeIFirstNativeSubB f d R₀ H₀ ξ S A (v, w) := by
  rw [typeIFirstNativeSubB, typeIFirstNativeSubB, typeIFirstSubfibre_offDiagonal S d A v w hw]

theorem typeIFirstNativeSubB_zero_of_not_mem_image (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ ξ : ℝ) (S : Finset TypeIFirstPair) (A : ℤ) (k : ℕ × ℤ)
    (hk : k ∉ S.image (typeIFirstNativeKey d A)) :
    typeIFirstNativeSubB f d R₀ H₀ ξ S A k = 0 := by
  classical
  have hempty : typeIFirstSubfibre S d A k = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hh := mem_filter.mp hp
    exact hk (mem_image.mpr ⟨p, hh.1, hh.2⟩)
  simp only [typeIFirstNativeSubB, hempty, sum_empty]

/-- Any spectral box uses the same complete finite coefficient energy. -/
theorem typeIFirstCoefficientEnergy_box_le (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ ξ : ℝ) (S : Finset TypeIFirstPair) (A : ℤ) (K : Finset (ℕ × ℤ)) :
    (∑ k ∈ K, ‖typeIFirstNativeSubB f d R₀ H₀ ξ S A k‖ ^ 2) ≤
      typeIFirstCoefficientEnergy f d R₀ H₀ ξ S A := by
  classical
  let J := S.image (typeIFirstNativeKey d A)
  calc
    _ = ∑ k ∈ K ∩ J, ‖typeIFirstNativeSubB f d R₀ H₀ ξ S A k‖ ^ 2 := by
      apply (sum_subset inter_subset_left ?_).symm
      intro k hk hkn
      have hj : k ∉ J := fun hj ↦ hkn (mem_inter.mpr ⟨hk, hj⟩)
      rw [typeIFirstNativeSubB_zero_of_not_mem_image f d R₀ H₀ ξ S A k hj, norm_zero, zero_pow (by decide)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ ↦ sq_nonneg _)

theorem typeIFirstNativeB_nondiagonal_box_le (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ ξ : ℝ) (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (a b : ZMod F) (A : ℤ) (V : Finset ℕ) (W : Finset ℤ) (hW : ∀ w ∈ W, w ≠ 0) :
    (∑ v ∈ V, ∑ w ∈ W, ‖typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v w‖ ^ 2) ≤
      typeIFirstCoefficientEnergy f d R₀ H₀ ξ
        (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F a b ×ˢ
          typeIFirstRowCarrier R H F a b) A) A := by
  classical
  let S := typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b
  calc
    _ = ∑ k ∈ V ×ˢ W, ‖typeIFirstNativeSubB f d R₀ H₀ ξ (typeIFirstOffDiagonal S A) A k‖ ^ 2 := by
      rw [sum_product]
      apply sum_congr rfl
      intro v hv
      apply sum_congr rfl
      intro w hw
      rw [typeIFirstNativeSubB_offDiagonal f d R₀ H₀ ξ S A v w (hW w hw)]
      rw [typeIFirstNativeSubB_native]
    _ ≤ _ := typeIFirstCoefficientEnergy_box_le f d R₀ H₀ ξ (typeIFirstOffDiagonal S A) A _

theorem typeIFirstNativeSubB_sq_le (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (S : Finset TypeIFirstPair) (A : ℤ) (k : ℕ × ℤ) (K : ℝ) (hK : 0 ≤ K)
    (hnorm : ∀ p ∈ S,
      ‖typeIFirstMellinColumn f d R₀ H₀ ξ p.1.1 p.1.2 *
        star (typeIFirstMellinColumn f d R₀ H₀ ξ p.2.1 p.2.2)‖ ≤ K) :
    ‖typeIFirstNativeSubB f d R₀ H₀ ξ S A k‖ ^ 2 ≤
      ((typeIFirstSubfibre S d A k).card : ℝ) ^ 2 * K ^ 2 := by
  classical
  have hh : ‖typeIFirstNativeSubB f d R₀ H₀ ξ S A k‖ ≤
      ((typeIFirstSubfibre S d A k).card : ℝ) * K := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _p ∈ typeIFirstSubfibre S d A k, K :=
        sum_le_sum fun p hp ↦ hnorm p (mem_filter.mp hp).1
      _ = _ := by simp
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (mul_pow _ _ _)

theorem typeIFirstCoefficientEnergy_le (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (S : Finset TypeIFirstPair) (A : ℤ) (K : ℝ) (hK : 0 ≤ K)
    (hnorm : ∀ p ∈ S,
      ‖typeIFirstMellinColumn f d R₀ H₀ ξ p.1.1 p.1.2 *
        star (typeIFirstMellinColumn f d R₀ H₀ ξ p.2.1 p.2.2)‖ ≤ K) :
    typeIFirstCoefficientEnergy f d R₀ H₀ ξ S A ≤
      (typeIFirstFibreEnergy S d A : ℝ) * K ^ 2 := by
  classical
  calc
    _ ≤ ∑ k ∈ S.image (typeIFirstNativeKey d A),
        ((typeIFirstSubfibre S d A k).card : ℝ) ^ 2 * K ^ 2 :=
      sum_le_sum fun k hk ↦ typeIFirstNativeSubB_sq_le f d R₀ H₀ ξ S A k K hK hnorm
    _ = _ := by simp only [typeIFirstFibreEnergy, Nat.cast_sum, Nat.cast_pow, sum_mul]

attribute [local irreducible] sieveDimension M26

theorem typeIFirstCoefficientEnergy_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (d : ℕ) (hd : 0 < d) (R₀ H₀ ξ : ℝ) (hR₀ : 0 ≤ R₀)
    (S : Finset TypeIFirstPair) (A : ℤ)
    (hS : ∀ p ∈ S,
      (0 < p.1.1 ∧ R₀ ≤ p.1.1 ∧ ((d * p.1.1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) ∧
      (0 < p.2.1 ∧ R₀ ≤ p.2.1 ∧ ((d * p.2.1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ))) :
    typeIFirstCoefficientEnergy f d R₀ H₀ ξ S A ≤
      (typeIFirstFibreEnergy S d A : ℝ) * N ^ (4 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hnorm (p : TypeIFirstPair) (hp : p ∈ S) :
      ‖typeIFirstMellinColumn f d R₀ H₀ ξ p.1.1 p.1.2 *
        star (typeIFirstMellinColumn f d R₀ H₀ ξ p.2.1 p.2.2)‖ ≤
          N ^ (2 / (10 : ℝ) ^ 18) := by
    obtain ⟨h₁, h₂⟩ := hS p hp
    rw [norm_mul, norm_star]
    have hcol₁ := typeIFirstMellinColumn_norm_M26 hN f hf d hd R₀ H₀ ξ
      p.1.1 p.1.2 hR₀ h₁.1 h₁.2.1 h₁.2.2
    have hcol₂ := typeIFirstMellinColumn_norm_M26 hN f hf d hd R₀ H₀ ξ
      p.2.1 p.2.2 hR₀ h₂.1 h₂.2.1 h₂.2.2
    calc
      _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) := by gcongr
      _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
  have hh := typeIFirstCoefficientEnergy_le f d R₀ H₀ ξ S A
    (N ^ (2 / (10 : ℝ) ^ 18)) (Real.rpow_nonneg hN0.le _) hnorm
  convert hh using 1
  rw [← Real.rpow_mul_natCast hN0.le]
  congr 2
  ring

end

end Erdos287.PairPrimeMoment
