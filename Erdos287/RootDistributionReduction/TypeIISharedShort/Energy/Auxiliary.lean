import Erdos287.RootDistributionReduction.TypeIISharedShort.Energy.Summation
import Erdos287.RootDistributionReduction.TypeIISharedShort.Energy.FourTerms

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def typeIISharedAuxiliaryCollisionCount (A N H : Finset ℕ) (K : ℕ) : ℕ :=
  ∑ q₁ ∈ A, ∑ q₂ ∈ A, ∑ t ∈ Icc 1 K, typeIISharedCollisionCount N H t (q₁ * q₂)

theorem typeIISharedAuxiliaryCollisionCount_product (A N H : Finset ℕ) (Q V Y K : ℕ)
    (hQ : 0 < Q) (hV : 0 < V) (hK : 0 < K)
    (hA : A ⊆ Ico Q (2 * Q)) (hN : N ⊆ Ico V (2 * V)) (hH : H ⊆ Icc 1 Y)
    (D : ℝ) (hD : 0 ≤ D) (hdiv : ∀ n ∈ N, (n.divisors.card : ℝ) ≤ D) :
    (typeIISharedAuxiliaryCollisionCount A N H K : ℝ) ≤
      (Q : ℝ) ^ 2 * ((Y : ℝ) ^ 2 / (Q : ℝ) ^ 2 + Y) *
        ((V : ℝ) ^ 2 / (Q : ℝ) ^ 2 * (1 + Real.log K) +
          (K : ℝ) * V + 2 * D * K * V * Y) := by
  let C : ℝ := (Y : ℝ) ^ 2 / (Q : ℝ) ^ 2 + Y
  let E : ℝ := (V : ℝ) ^ 2 / (Q : ℝ) ^ 2 * (1 + Real.log K) +
    (K : ℝ) * V + 2 * D * K * V * Y
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hL : 0 ≤ 1 + Real.log (K : ℝ) := by
    have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith only [Real.log_nonneg hk]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hrow : ∀ q₁ ∈ A, ∀ q₂ ∈ A,
      (∑ t ∈ Icc 1 K, (typeIISharedCollisionCount N H t (q₁ * q₂) : ℝ)) ≤ C * E := by
    intro q₁ hq₁ q₂ hq₂
    have hl₁ := (mem_Ico.mp (hA hq₁)).1
    have hl₂ := (mem_Ico.mp (hA hq₂)).1
    have hJ : 0 < q₁ * q₂ := Nat.mul_pos (hQ.trans_le hl₁) (hQ.trans_le hl₂)
    have hJJ : (Q : ℝ) ^ 2 ≤ ((q₁ * q₂ : ℕ) : ℝ) := by
      have hh : Q * Q ≤ q₁ * q₂ := Nat.mul_le_mul hl₁ hl₂
      simpa only [pow_two, Nat.cast_mul] using
        (Nat.cast_le.mpr hh : ((Q * Q : ℕ) : ℝ) ≤ ((q₁ * q₂ : ℕ) : ℝ))
    have h₁ : (Y : ℝ) ^ 2 / ((q₁ * q₂ : ℕ) : ℝ) + Y ≤ C :=
      add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hQR 2) hJJ) le_rfl
    have h₂ : (V : ℝ) ^ 2 / ((q₁ * q₂ : ℕ) : ℝ) * (1 + Real.log K) +
        (K : ℝ) * V + 2 * D * K * V * Y ≤ E :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hQR 2) hJJ) hL) le_rfl) le_rfl
    exact (typeIISharedCollisionCount_sum N H (q₁ * q₂) V Y K hJ hV hN hH D hD hdiv).trans
      (mul_le_mul h₁ h₂ (by positivity) hC)
  have hc : (A.card : ℝ) ≤ Q := by exact_mod_cast typeIFirst_Ico_card_le A Q hA
  calc
    _ = ∑ q₁ ∈ A, ∑ q₂ ∈ A, ∑ t ∈ Icc 1 K,
        (typeIISharedCollisionCount N H t (q₁ * q₂) : ℝ) := by
      simp only [typeIISharedAuxiliaryCollisionCount, Nat.cast_sum]
    _ ≤ ∑ _q₁ ∈ A, ∑ _q₂ ∈ A, C * E :=
      sum_le_sum fun q₁ hq₁ => sum_le_sum fun q₂ hq₂ => hrow q₁ hq₁ q₂ hq₂
    _ = (A.card : ℝ) ^ 2 * C * E := by simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (Q : ℝ) ^ 2 * C * E := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2) hC) hE
    _ = _ := rfl

theorem typeIISharedAuxiliaryCollisionCount_bound (A N H : Finset ℕ) (Q V Y K : ℕ)
    (hQ : 0 < Q) (hV : 0 < V) (hK : 0 < K)
    (hA : A ⊆ Ico Q (2 * Q)) (hN : N ⊆ Ico V (2 * V)) (hH : H ⊆ Icc 1 Y)
    (D : ℝ) (hD : 1 ≤ D) (hdiv : ∀ n ∈ N, (n.divisors.card : ℝ) ≤ D)
    (S : ℝ) (hS : 0 < S) (hKY : (Q : ℝ) ^ 2 ≤ Y)
    (hKS : (K : ℝ) ≤ V / S) (hQY : (Q : ℝ) ^ 2 * Y ≤ S)
    (hQQ : (Q : ℝ) ^ 4 ≤ S) :
    (typeIISharedAuxiliaryCollisionCount A N H K : ℝ) ≤
      12 * D * (1 + Real.log K) * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2) := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hY1 : (1 : ℝ) ≤ Y := (one_le_pow₀ hQ1).trans hKY
  have hL : 1 ≤ 1 + Real.log (K : ℝ) := by
    have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith only [Real.log_nonneg hk]
  calc
    _ ≤ _ := typeIISharedAuxiliaryCollisionCount_product A N H Q V Y K hQ hV hK
      hA hN hH D (zero_le_one.trans hD) hdiv
    _ ≤ 3 * D * (1 + Real.log K) * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2 +
        (K : ℝ) * V * Y ^ 3 + (V : ℝ) ^ 2 * Y + (K : ℝ) * V * Y ^ 2 * Q ^ 2) :=
      typeIISharedEnergy_product_four_terms hQR (by positivity) hY1 (by positivity) hD hL
    _ ≤ 3 * D * (1 + Real.log K) * (4 * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (typeIISharedEnergy_four_terms hQR (by positivity) hKY
        (by positivity) hS hKS hQY hQQ) (by positivity)
    _ = _ := by ring

end
end Erdos287.PairPrimeMoment
