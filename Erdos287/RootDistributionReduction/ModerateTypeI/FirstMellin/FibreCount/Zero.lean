import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.NativeBox
import Erdos287.RootDistributionReduction.ModerateTypeI.Diagonal

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def typeIFirstDiagonal (S : Finset TypeIFirstPair) (A : ℤ) : Finset TypeIFirstPair :=
  S.filter (fun p ↦ typeIFirstNativeFrequency A p = 0)

theorem typeIFirstDiagonal_card_eq (R H : Finset ℕ) (A : ℤ) (hA : A ≠ 0) :
    (typeIFirstDiagonal ((R ×ˢ H) ×ˢ (R ×ˢ H)) A).card =
      ∑ r ∈ R, ∑ h ∈ H, (typeIDiagonalFibre R H r h).card := by
  classical
  let T := (R ×ˢ H).sigma (fun p ↦ typeIDiagonalFibre R H p.1 p.2)
  have hc : (typeIFirstDiagonal ((R ×ˢ H) ×ˢ (R ×ˢ H)) A).card = T.card := by
    apply card_bij (fun p hp ↦ (⟨(p.1.1, p.2.2), (p.2.1, p.1.2)⟩ : Σ _ : ℕ × ℕ, ℕ × ℕ))
    · intro p hp
      have hh := mem_filter.mp hp
      have hi := mem_product.mp hh.1
      have h₁ := mem_product.mp hi.1
      have h₂ := mem_product.mp hi.2
      apply mem_sigma.mpr
      refine ⟨mem_product.mpr ⟨h₁.1, h₂.2⟩, mem_filter.mpr ⟨mem_product.mpr ⟨h₂.1, h₁.2⟩, ?_⟩⟩
      have hz : (p.1.2 : ℤ) * p.2.1 - (p.2.2 : ℤ) * p.1.1 = 0 :=
        (mul_eq_zero.mp hh.2).resolve_left hA
      have he : p.2.1 * p.1.2 = p.1.1 * p.2.2 := by
        apply Int.natCast_inj.mp
        push_cast
        nlinarith only [hz]
      exact he
    · intro p hp q hq he
      have h₁ := congrArg (fun z : Σ _ : ℕ × ℕ, ℕ × ℕ ↦ z.1.1) he
      have h₂ := congrArg (fun z : Σ _ : ℕ × ℕ, ℕ × ℕ ↦ z.2.2) he
      have h₃ := congrArg (fun z : Σ _ : ℕ × ℕ, ℕ × ℕ ↦ z.2.1) he
      have h₄ := congrArg (fun z : Σ _ : ℕ × ℕ, ℕ × ℕ ↦ z.1.2) he
      exact Prod.ext (Prod.ext h₁ h₂) (Prod.ext h₃ h₄)
    · rintro ⟨⟨r, h⟩, ⟨r', h'⟩⟩ hp
      have hh := mem_sigma.mp hp
      have h₁ := mem_product.mp hh.1
      have h₂ := mem_filter.mp hh.2
      refine ⟨((r, h'), (r', h)), ?_, rfl⟩
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨h₁.1, (mem_product.mp h₂.1).2⟩,
        mem_product.mpr ⟨(mem_product.mp h₂.1).1, h₁.2⟩⟩, ?_⟩
      have he : (r' : ℤ) * h' = (r : ℤ) * h := by exact_mod_cast h₂.2
      dsimp only [typeIFirstNativeFrequency]
      have hz : (h' : ℤ) * r' - (h : ℤ) * r = 0 := by nlinarith only [he]
      rw [hz, mul_zero]
  rw [hc]
  simp only [T, card_sigma, sum_product]

theorem typeIFirstDiagonal_sum_residue_card_le
    (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (S : ZMod F → ZMod F → Finset TypeIFirstPair)
    (hS : ∀ a b, S a b ⊆ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b)
    (A : ℤ) :
    (∑ a : ZMod F, ∑ b : ZMod F, (typeIFirstDiagonal (S a b) A).card) ≤
      (typeIFirstDiagonal ((R ×ˢ H) ×ˢ (R ×ˢ H)) A).card := by
  classical
  let D := typeIFirstDiagonal ((R ×ˢ H) ×ˢ (R ×ˢ H)) A
  calc
    _ ≤ ∑ a : ZMod F, ∑ b : ZMod F,
        ((D.filter (fun p ↦ (p.1.1 : ZMod F) = a)).filter
          (fun p ↦ (p.1.2 : ZMod F) = b)).card := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      apply card_le_card
      intro p hp
      have hh := mem_filter.mp hp
      have hrow := mem_product.mp (hS a b hh.1)
      have h₁ := mem_filter.mp hrow.1
      have h₂ := mem_filter.mp hrow.2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨h₁.1, h₂.1⟩, hh.2⟩, h₁.2.1⟩, h₁.2.2⟩
    _ = _ := by
      have hb (a : ZMod F) : (∑ b : ZMod F,
          ((D.filter (fun p ↦ (p.1.1 : ZMod F) = a)).filter
            (fun p ↦ (p.1.2 : ZMod F) = b)).card) =
          (D.filter (fun p ↦ (p.1.1 : ZMod F) = a)).card := by
        exact (card_eq_sum_card_fiberwise (t := univ)
          (fun p hp ↦ mem_univ _) (f := fun p : TypeIFirstPair ↦ (p.1.2 : ZMod F))).symm
      simp_rw [hb]
      exact (card_eq_sum_card_fiberwise (t := univ)
        (fun p hp ↦ mem_univ _) (f := fun p : TypeIFirstPair ↦ (p.1.1 : ZMod F))).symm

theorem typeIFirstSubfibre_zero_sum_card_le (S : Finset TypeIFirstPair) (d : ℕ) (A : ℤ)
    (V : Finset ℕ) :
    (∑ v ∈ V, (typeIFirstSubfibre S d A (v, 0)).card) ≤ (typeIFirstDiagonal S A).card := by
  classical
  have he (v : ℕ) : typeIFirstSubfibre S d A (v, 0) =
      (typeIFirstDiagonal S A).filter (fun p ↦ typeIFirstNativeModulus d p = v) := by
    ext p
    simp [typeIFirstSubfibre, typeIFirstDiagonal, typeIFirstNativeKey, and_comm, and_left_comm, and_assoc]
  simp_rw [he]
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le _ _

theorem typeIFirstNativeSubB_zero_l1_le
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (S : ZMod F → ZMod F → Finset TypeIFirstPair)
    (hS : ∀ a b, S a b ⊆ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b)
    (A : ℤ) (V : Finset ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hnorm : ∀ a b p, p ∈ S a b →
      ‖typeIFirstMellinColumn f d R₀ H₀ ξ p.1.1 p.1.2 *
        star (typeIFirstMellinColumn f d R₀ H₀ ξ p.2.1 p.2.2)‖ ≤ K) :
    (∑ a : ZMod F, ∑ b : ZMod F, ∑ v ∈ V,
      ‖typeIFirstNativeSubB f d R₀ H₀ ξ (S a b) A (v, 0)‖) ≤
        (typeIFirstDiagonal ((R ×ˢ H) ×ˢ (R ×ˢ H)) A).card * K := by
  classical
  calc
    _ ≤ ∑ a : ZMod F, ∑ b : ZMod F, ∑ v ∈ V,
        ((typeIFirstSubfibre (S a b) d A (v, 0)).card : ℝ) * K := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      apply sum_le_sum
      intro v hv
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _p ∈ typeIFirstSubfibre (S a b) d A (v, 0), K :=
          sum_le_sum fun p hp ↦ hnorm a b p (mem_filter.mp hp).1
        _ = _ := by simp
    _ = ((∑ a : ZMod F, ∑ b : ZMod F, ∑ v ∈ V,
        (typeIFirstSubfibre (S a b) d A (v, 0)).card : ℕ) : ℝ) * K := by
      simp only [Nat.cast_sum, sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hK
      exact_mod_cast (sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦
        typeIFirstSubfibre_zero_sum_card_le (S a b) d A V).trans
          (typeIFirstDiagonal_sum_residue_card_le R H F S hS A)

attribute [local irreducible] sieveDimension M26

theorem typeIFirstNativeSubB_zero_l1_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (d : ℕ) (hd : 0 < d) (R₀ H₀ ξ : ℝ) (hR₀ : 0 ≤ R₀)
    (R H : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r ∧ R₀ ≤ r ∧ ((d * r : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (hH : ∀ h ∈ H, 0 < h)
    (hprod : ∀ r ∈ R, ∀ h ∈ H, ((r * h : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (F : ℕ) [NeZero F] (S : ZMod F → ZMod F → Finset TypeIFirstPair)
    (hS : ∀ a b, S a b ⊆ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b)
    (A : ℤ) (hA : A ≠ 0) (V : Finset ℕ) :
    (∑ a : ZMod F, ∑ b : ZMod F, ∑ v ∈ V,
      ‖typeIFirstNativeSubB f d R₀ H₀ ξ (S a b) A (v, 0)‖) ≤
        N ^ (3 / (10 : ℝ) ^ 18) * R.card * H.card := by
  have hN0 := pos_of_M26_quarter_le hN
  have hnorm (a b : ZMod F) (p : TypeIFirstPair) (hp : p ∈ S a b) :
      ‖typeIFirstMellinColumn f d R₀ H₀ ξ p.1.1 p.1.2 *
        star (typeIFirstMellinColumn f d R₀ H₀ ξ p.2.1 p.2.2)‖ ≤ N ^ (2 / (10 : ℝ) ^ 18) := by
    have hh := mem_product.mp (hS a b hp)
    have h₁ := hR p.1.1 (mem_product.mp (mem_filter.mp hh.1).1).1
    have h₂ := hR p.2.1 (mem_product.mp (mem_filter.mp hh.2).1).1
    rw [norm_mul, norm_star]
    calc
      _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) :=
        mul_le_mul (typeIFirstMellinColumn_norm_M26 hN f hf d hd R₀ H₀ ξ
          p.1.1 p.1.2 hR₀ h₁.1 h₁.2.1 h₁.2.2)
          (typeIFirstMellinColumn_norm_M26 hN f hf d hd R₀ H₀ ξ
            p.2.1 p.2.2 hR₀ h₂.1 h₂.2.1 h₂.2.2) (norm_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
  have hbase := typeIFirstNativeSubB_zero_l1_le f d R₀ H₀ ξ R H F S hS A V
    (N ^ (2 / (10 : ℝ) ^ 18)) (Real.rpow_nonneg hN0.le _) hnorm
  rw [typeIFirstDiagonal_card_eq R H A hA] at hbase
  have hcount := typeIDiagonal_count_M26 hN R H (fun r hr ↦ (hR r hr).1) hH hprod
  push_cast at hbase
  apply hbase.trans
  apply (mul_le_mul_of_nonneg_right hcount (Real.rpow_nonneg hN0.le _)).trans_eq
  have he : N ^ (1 / (10 : ℝ) ^ 18) * N ^ (2 / (10 : ℝ) ^ 18) =
      N ^ (3 / (10 : ℝ) ^ 18) := by rw [← Real.rpow_add hN0]; congr 1; ring
  calc
    _ = (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (2 / (10 : ℝ) ^ 18)) * R.card * H.card := by ring
    _ = _ := by rw [he]

theorem typeIFirstNativeB_zero_l1_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (d : ℕ) (hd : 0 < d) (R₀ H₀ ξ : ℝ) (hR₀ : 0 ≤ R₀)
    (R H : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r ∧ R₀ ≤ r ∧ ((d * r : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (hH : ∀ h ∈ H, 0 < h)
    (hprod : ∀ r ∈ R, ∀ h ∈ H, ((r * h : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (F : ℕ) [NeZero F] (A : ℤ) (hA : A ≠ 0) (V : Finset ℕ) :
    (∑ a : ZMod F, ∑ b : ZMod F, ∑ v ∈ V,
      ‖typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v 0‖) ≤
        N ^ (3 / (10 : ℝ) ^ 18) * R.card * H.card := by
  have hh := typeIFirstNativeSubB_zero_l1_M26 hN f hf d hd R₀ H₀ ξ hR₀ R H hR hH hprod F
    (fun a b ↦ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b)
    (fun a b ↦ Subset.rfl) A hA V
  simpa only [typeIFirstNativeSubB_native] using hh

end

end Erdos287.PairPrimeMoment
