import Erdos287.RootDistributionReduction.TypeIISharedShort.Energy.M26

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem sharedShort_overlap_div_le {X Q J G : ℝ} (hX : 0 ≤ X) (hQ : 0 < Q)
    (hJ : 0 < J) (hQJ : Q ^ 2 ≤ G * J) : X / J ≤ G * (X / Q ^ 2) := by
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hJ (pow_pos hQ 2)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hQJ hX]

theorem sharedShortCollisionCount_overlap_sum (N H : Finset ℕ) (J Q V Y K : ℕ)
    (hJ : 0 < J) (hQ : 0 < Q) (hV : 0 < V) (hK : 0 < K)
    (hN : N ⊆ Ico V (2 * V)) (hH : H ⊆ Icc 1 Y)
    (D G : ℝ) (hD : 0 ≤ D) (hG : 1 ≤ G)
    (hdiv : ∀ n ∈ N, (n.divisors.card : ℝ) ≤ D)
    (hQJ : (Q : ℝ) ^ 2 ≤ G * J) :
    (∑ t ∈ Icc 1 K, (typeIISharedCollisionCount N H t J : ℝ)) ≤
      G ^ 2 * (((Y : ℝ) ^ 2 / (Q : ℝ) ^ 2 + Y) *
        ((V : ℝ) ^ 2 / (Q : ℝ) ^ 2 * (1 + Real.log K) +
          (K : ℝ) * V + 2 * D * K * V * Y)) := by
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hL : 0 ≤ 1 + Real.log K := by
    have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith only [Real.log_nonneg hk]
  have h₁ : (Y : ℝ) ^ 2 / J + Y ≤ G * ((Y : ℝ) ^ 2 / (Q : ℝ) ^ 2 + Y) := by
    calc
      _ ≤ G * ((Y : ℝ) ^ 2 / (Q : ℝ) ^ 2) + G * Y :=
        add_le_add (sharedShort_overlap_div_le (sq_nonneg _) hQR hJR hQJ)
          (le_mul_of_one_le_left (Nat.cast_nonneg Y) hG)
      _ = _ := by ring
  have h₂ : (V : ℝ) ^ 2 / J * (1 + Real.log K) + (K : ℝ) * V + 2 * D * K * V * Y ≤
      G * ((V : ℝ) ^ 2 / (Q : ℝ) ^ 2 * (1 + Real.log K) +
        (K : ℝ) * V + 2 * D * K * V * Y) := by
    calc
      _ ≤ G * ((V : ℝ) ^ 2 / (Q : ℝ) ^ 2) * (1 + Real.log K) +
          G * ((K : ℝ) * V) + G * (2 * D * K * V * Y) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right
          (sharedShort_overlap_div_le (sq_nonneg _) hQR hJR hQJ) hL)
          (le_mul_of_one_le_left (by positivity) hG))
          (le_mul_of_one_le_left (by positivity) hG)
      _ = _ := by ring
  calc
    _ ≤ _ := typeIISharedCollisionCount_sum N H J V Y K hJ hV hN hH D hD hdiv
    _ ≤ (G * ((Y : ℝ) ^ 2 / (Q : ℝ) ^ 2 + Y)) *
        (G * ((V : ℝ) ^ 2 / (Q : ℝ) ^ 2 * (1 + Real.log K) +
          (K : ℝ) * V + 2 * D * K * V * Y)) :=
      mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ = _ := by ring

theorem sharedShort_lcm_modulus_lower (q₁ q₂ J Q : ℕ) (G : ℝ)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (h₁ : Q ≤ q₁) (h₂ : Q ≤ q₂)
    (hJ : Nat.lcm q₁ q₂ ∣ J) (hJJ : 0 < J) (hg : (Nat.gcd q₁ q₂ : ℝ) ≤ G) :
    (Q : ℝ) ^ 2 ≤ G * J := by
  have hl := Nat.le_of_dvd hJJ hJ
  have hprod : ((q₁ * q₂ : ℕ) : ℝ) =
      (Nat.gcd q₁ q₂ : ℝ) * (Nat.lcm q₁ q₂ : ℝ) := by
    exact_mod_cast (Nat.gcd_mul_lcm q₁ q₂).symm
  calc
    _ ≤ ((q₁ * q₂ : ℕ) : ℝ) := by
      simpa only [pow_two, Nat.cast_mul] using (Nat.cast_le.mpr (Nat.mul_le_mul h₁ h₂) :
        ((Q * Q : ℕ) : ℝ) ≤ ((q₁ * q₂ : ℕ) : ℝ))
    _ = _ := hprod
    _ ≤ _ := mul_le_mul hg (Nat.cast_le.mpr hl) (by positivity)
      ((by positivity : (0 : ℝ) ≤ Nat.gcd q₁ q₂).trans hg)

def sharedShortLcmCollisionCount (A N H : Finset ℕ) (K : ℕ) (G : ℝ) (J : ℕ → ℕ → ℕ) : ℕ :=
  ∑ q₁ ∈ A, ∑ q₂ ∈ A,
    if (Nat.gcd q₁ q₂ : ℝ) ≤ G then ∑ t ∈ Icc 1 K, typeIISharedCollisionCount N H t (J q₁ q₂) else 0

theorem sharedShortLcmCollisionCount_product (A N H : Finset ℕ) (Q V Y K : ℕ)
    (hQ : 0 < Q) (hV : 0 < V) (hK : 0 < K)
    (hA : A ⊆ Ico Q (2 * Q)) (hN : N ⊆ Ico V (2 * V)) (hH : H ⊆ Icc 1 Y)
    (D G : ℝ) (hD : 0 ≤ D) (hG : 1 ≤ G)
    (hdiv : ∀ n ∈ N, (n.divisors.card : ℝ) ≤ D) (J : ℕ → ℕ → ℕ)
    (hJ : ∀ q₁ ∈ A, ∀ q₂ ∈ A, Nat.lcm q₁ q₂ ∣ J q₁ q₂ ∧ 0 < J q₁ q₂) :
    (sharedShortLcmCollisionCount A N H K G J : ℝ) ≤
      G ^ 2 * ((Q : ℝ) ^ 2 * ((Y : ℝ) ^ 2 / (Q : ℝ) ^ 2 + Y) *
        ((V : ℝ) ^ 2 / (Q : ℝ) ^ 2 * (1 + Real.log K) +
          (K : ℝ) * V + 2 * D * K * V * Y)) := by
  let C := ((Y : ℝ) ^ 2 / (Q : ℝ) ^ 2 + Y) *
    ((V : ℝ) ^ 2 / (Q : ℝ) ^ 2 * (1 + Real.log K) +
      (K : ℝ) * V + 2 * D * K * V * Y)
  have hL : 0 ≤ 1 + Real.log K := by
    have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith only [Real.log_nonneg hk]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hrow : ∀ q₁ ∈ A, ∀ q₂ ∈ A,
      ((if (Nat.gcd q₁ q₂ : ℝ) ≤ G then
        ∑ t ∈ Icc 1 K, typeIISharedCollisionCount N H t (J q₁ q₂) else 0 : ℕ) : ℝ) ≤ G ^ 2 * C := by
    intro q₁ hq₁ q₂ hq₂
    by_cases hg : (Nat.gcd q₁ q₂ : ℝ) ≤ G
    · simp only [ite_eq_left hg, Nat.cast_sum]
      have hl₁ := (mem_Ico.mp (hA hq₁)).1
      have hl₂ := (mem_Ico.mp (hA hq₂)).1
      exact sharedShortCollisionCount_overlap_sum N H (J q₁ q₂) Q V Y K
        (hJ q₁ hq₁ q₂ hq₂).2 hQ hV hK hN hH D G hD hG hdiv
        (sharedShort_lcm_modulus_lower q₁ q₂ (J q₁ q₂) Q G
          (hQ.trans_le hl₁) (hQ.trans_le hl₂) hl₁ hl₂
          (hJ q₁ hq₁ q₂ hq₂).1 (hJ q₁ hq₁ q₂ hq₂).2 hg)
    · simp only [ite_eq_right hg, Nat.cast_zero]
      positivity
  have hc : (A.card : ℝ) ≤ Q := by exact_mod_cast typeIFirst_Ico_card_le A Q hA
  calc
    _ = ∑ q₁ ∈ A, ∑ q₂ ∈ A,
        ((if (Nat.gcd q₁ q₂ : ℝ) ≤ G then
          ∑ t ∈ Icc 1 K, typeIISharedCollisionCount N H t (J q₁ q₂) else 0 : ℕ) : ℝ) := by
      simp only [sharedShortLcmCollisionCount, Nat.cast_sum]
    _ ≤ ∑ _q₁ ∈ A, ∑ _q₂ ∈ A, G ^ 2 * C :=
      sum_le_sum fun q₁ hq₁ ↦ sum_le_sum fun q₂ hq₂ ↦ hrow q₁ hq₁ q₂ hq₂
    _ = (A.card : ℝ) ^ 2 * (G ^ 2 * C) := by simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (Q : ℝ) ^ 2 * (G ^ 2 * C) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2) (by positivity)
    _ = _ := by dsimp [C]; ring

theorem sharedShortLcmCollisionCount_bound (A N H : Finset ℕ) (Q V Y K : ℕ)
    (hQ : 0 < Q) (hV : 0 < V) (hK : 0 < K)
    (hA : A ⊆ Ico Q (2 * Q)) (hN : N ⊆ Ico V (2 * V)) (hH : H ⊆ Icc 1 Y)
    (D G : ℝ) (hD : 1 ≤ D) (hG : 1 ≤ G)
    (hdiv : ∀ n ∈ N, (n.divisors.card : ℝ) ≤ D) (J : ℕ → ℕ → ℕ)
    (hJ : ∀ q₁ ∈ A, ∀ q₂ ∈ A, Nat.lcm q₁ q₂ ∣ J q₁ q₂ ∧ 0 < J q₁ q₂)
    (S : ℝ) (hS : 0 < S) (hQY : (Q : ℝ) ^ 2 ≤ Y)
    (hKS : (K : ℝ) ≤ V / S) (hYS : (Q : ℝ) ^ 2 * Y ≤ S) (hQQ : (Q : ℝ) ^ 4 ≤ S) :
    (sharedShortLcmCollisionCount A N H K G J : ℝ) ≤
      G ^ 2 * (12 * D * (1 + Real.log K) * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2)) := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hY1 : (1 : ℝ) ≤ Y := (one_le_pow₀ hQ1).trans hQY
  have hL : 1 ≤ 1 + Real.log K := by
    have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith only [Real.log_nonneg hk]
  apply (sharedShortLcmCollisionCount_product A N H Q V Y K hQ hV hK hA hN hH
    D G (zero_le_one.trans hD) hG hdiv J hJ).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg G)
  calc
    _ ≤ 3 * D * (1 + Real.log K) * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2 +
        (K : ℝ) * V * Y ^ 3 + (V : ℝ) ^ 2 * Y + (K : ℝ) * V * Y ^ 2 * Q ^ 2) :=
      typeIISharedEnergy_product_four_terms hQR (by positivity) hY1 (by positivity) hD hL
    _ ≤ 3 * D * (1 + Real.log K) * (4 * ((V : ℝ) ^ 2 * Y ^ 2 / (Q : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (typeIISharedEnergy_four_terms hQR (by positivity) hQY
        (by positivity) hS hKS hYS hQQ) (by positivity)
    _ = _ := by ring

end

end Erdos287.PairPrimeMoment
