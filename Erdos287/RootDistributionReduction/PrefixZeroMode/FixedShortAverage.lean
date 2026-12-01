import Erdos287.RootDistributionReduction.PrefixZeroMode.WeightedRatioMean

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage
open scoped Classical

/-- Unit support removes the moving common factor from both coefficient masks. -/
theorem ratioError_common_coprime_masks (U V : Finset ℕ) (a b : ℕ → ℂ)
    (A B s q : ℕ) (hsq : s ∣ q) (ρ : (ZMod q)ˣ) :
    ratioError U V (fun n => if n.Coprime (A * s) then a n else 0)
      (fun n => if n.Coprime (B * s) then b n else 0) q ρ =
    ratioError U V (fun n => if n.Coprime A then a n else 0)
      (fun n => if n.Coprime B then b n else 0) q ρ := by
  rw [ratioError_eq_kernel, ratioError_eq_kernel]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  by_cases hmq : m.Coprime q
  · by_cases hnq : n.Coprime q
    · have hms := Nat.Coprime.of_dvd_right hsq hmq
      have hns := Nat.Coprime.of_dvd_right hsq hnq
      by_cases hmA : m.Coprime A
      · rw [if_pos (hmA.mul_right hms), if_pos hmA]
        by_cases hnB : n.Coprime B
        · rw [if_pos (hnB.mul_right hns), if_pos hnB]
        · have hnBs : ¬n.Coprime (B * s) := fun h => hnB (Nat.coprime_mul_iff_right.mp h).1
          rw [if_neg hnBs, if_neg hnB]
      · have hmAs : ¬m.Coprime (A * s) := fun h => hmA (Nat.coprime_mul_iff_right.mp h).1
        rw [if_neg hmAs, if_neg hmA]
        simp only [zero_mul]
    · simp [ratioKernel, Nat.coprime_mul_iff_left, hnq]
  · simp [ratioKernel, Nat.coprime_mul_iff_left, hmq]

theorem maximalRatioError_common_coprime_masks (a b : ℕ → ℂ) (M A B s q : ℕ)
    (hsq : s ∣ q) :
    maximalRatioError (fun n => if n.Coprime (A * s) then a n else 0)
      (fun n => if n.Coprime (B * s) then b n else 0) M q =
    maximalRatioError (fun n => if n.Coprime A then a n else 0)
      (fun n => if n.Coprime B then b n else 0) M q := by
  unfold maximalRatioError
  congr 1
  funext ρ
  rw [ratioError_common_coprime_masks _ _ _ _ _ _ _ _ hsq]

/-- Dyadic averaging retains the reciprocal common-short scale before Cauchy. -/
theorem common_short_nonnegative_mean_le (g L S H J : ℕ) (hg : 0 < g)
    (hL : 0 < L) (hS : 0 < S) (T : Finset ℕ)
    (hTS : ∀ s ∈ T, S ≤ s) (hTH : ∀ s ∈ T, g * s ≤ H)
    (E : ℕ → ℝ) (hE : ∀ q ∈ Icc 1 H, 0 ≤ E q) :
    (∑ s ∈ T, (s.divisors.card : ℝ) ^ J / ((s : ℝ) * L) * E (g * s)) ≤
      (1 / ((S : ℝ) * L)) * ∑ q ∈ Icc 1 H, (q.divisors.card : ℝ) ^ J * E q := by
  have hmap (s : ℕ) (hs : s ∈ T) : g * s ∈ Icc 1 H :=
    mem_Icc.mpr ⟨Nat.mul_pos hg (hS.trans_le (hTS s hs)), hTH s hs⟩
  have hinj : Set.InjOn (fun s : ℕ => g * s) (T : Set ℕ) := by
    intro s hs t ht he
    exact Nat.eq_of_mul_eq_mul_left hg he
  calc
    _ ≤ ∑ s ∈ T, (1 / ((S : ℝ) * L)) *
        (( (g * s).divisors.card : ℝ) ^ J * E (g * s)) := by
      apply sum_le_sum
      intro s hs
      have hspos : 0 < s := hS.trans_le (hTS s hs)
      have hτ : (s.divisors.card : ℝ) ^ J ≤ ((g * s).divisors.card : ℝ) ^ J := by
        apply pow_le_pow_left₀ (by positivity)
        exact_mod_cast ProgressionDivisors.divisor_card_le_of_dvd
          (Nat.mul_pos hg hspos).ne' (dvd_mul_left s g)
      have hrec : (1 : ℝ) / ((s : ℝ) * L) ≤ 1 / ((S : ℝ) * L) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hTS s hs) (Nat.cast_nonneg L))
      calc
        _ = (1 / ((s : ℝ) * L)) * ((s.divisors.card : ℝ) ^ J * E (g * s)) := by ring
        _ ≤ _ := mul_le_mul hrec
          (mul_le_mul_of_nonneg_right hτ (hE _ (hmap s hs)))
          (mul_nonneg (by positivity) (hE _ (hmap s hs))) (by positivity)
    _ = (1 / ((S : ℝ) * L)) *
        ∑ q ∈ T.image (fun s => g * s), (q.divisors.card : ℝ) ^ J * E q := by
      rw [← mul_sum, sum_image hinj]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hq
        exact hmap s hs
      · intro q hq _
        exact mul_nonneg (by positivity) (hE q hq)

/-- Actual moving masks and arbitrary original unit classes share one fixed weighted B2 mean. -/
theorem common_short_ratio_mean_le (a b : ℕ → ℂ) (M A B g L S H J : ℕ)
    (hg : 0 < g) (hL : 0 < L) (hS : 0 < S) (T : Finset ℕ)
    (hTS : ∀ s ∈ T, S ≤ s) (hTH : ∀ s ∈ T, g * s ≤ H) :
    (∑ s ∈ T, (s.divisors.card : ℝ) ^ J / ((s : ℝ) * L) *
      maximalRatioError (fun n => if n.Coprime (A * s) then a n else 0)
        (fun n => if n.Coprime (B * s) then b n else 0) M (g * s)) ≤
      (1 / ((S : ℝ) * L)) * divisorWeightedRatioMean
        (fun n => if n.Coprime A then a n else 0)
        (fun n => if n.Coprime B then b n else 0) M H J := by
  simp_rw [maximalRatioError_common_coprime_masks a b M A B _ _ (dvd_mul_left _ g)]
  apply common_short_nonnegative_mean_le g L S H J hg hL hS T hTS hTH
  intro q hq
  letI : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
  exact maximalRatioError_nonneg _ _ M q

end
end Erdos287.PairPrimeMoment
