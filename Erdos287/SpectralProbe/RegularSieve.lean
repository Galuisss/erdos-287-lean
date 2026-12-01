import Erdos287.SpectralProbe.RegularEigenCoefficients

/-! Summation of the actual regular-eigenvector spectral bounds up to height T. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare
open scoped Classical

lemma regular_frequency_budget {T : ℝ} (hT : 1 ≤ T) :
    Real.exp 300000 + 1000000 * (T + 2) ^ 2 ≤ Real.exp 300000 * (1 + T) ^ 2 := by
  have he : (3000000 : ℝ) ≤ Real.exp 300000 := by
    have he0 : (150001 : ℝ) ≤ Real.exp 150000 := by linarith [Real.add_one_le_exp (150000 : ℝ)]
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 150001) he0 2
    have heq : Real.exp (150000 : ℝ) ^ 2 = Real.exp 300000 := by
      rw [pow_two, ← Real.exp_add]
      norm_num
    rw [heq] at hh
    norm_num at hh
    linarith
  have hp : (T + 2) ^ 2 ≤ 3 * ((1 + T) ^ 2 - 1) := by nlinarith
  have hn : 0 ≤ (1 + T) ^ 2 - 1 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1000000)
  have h2 := mul_le_mul_of_nonneg_right he hn
  nlinarith only [h1, h2]

theorem fixed_regular_large_sieve {ι : Type*} {N : ℕ} (hN : 0 < N)
    (v : ι → (surfaceLaplacian hN).domain) (hv : Orthonormal ℂ (fun j => (v j).val))
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (J : Finset ι) (t : ι → ℝ) {T : ℝ} (hT : 1 ≤ T)
    (ht : ∀ j ∈ J, 0 ≤ t j ∧ t j ≤ T)
    (heig : ∀ j, surfaceLaplacian hN (v j) = ((1 / 4 + t j ^ 2 : ℝ) : ℂ) • (v j).val) :
    ∑ j ∈ J, ‖∑ n ∈ I, a n * regularCoefficient hN (v j) (t j) (heig j) n‖ ^ 2 /
      Real.cosh (Real.pi * t j) ≤
      Real.exp 300000 * (1 + T) ^ 2 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  classical
  let w : ι → ℝ := fun j => ‖∑ n ∈ I, a n * regularCoefficient hN (v j) (t j) (heig j) n‖ ^ 2 /
    Real.cosh (Real.pi * t j)
  let M : ℝ := (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2
  let JL := J.filter (fun j => t j ≤ 10)
  let JH := J.filter (fun j => 10 < t j)
  let B : ℕ := ⌊T⌋₊
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hlow : (∑ j ∈ JL, w j) ≤ Real.exp 300000 * M := by
    have hh := fixed_low_regular_large_sieve hN v hv I a hP hn0 hnP JL t (fun j hj => by
      have hj' := Finset.mem_filter.mp hj
      rw [abs_of_nonneg (ht j hj'.1).1]
      exact hj'.2) heig
    simpa only [w, M, mul_assoc] using hh
  have hmap : ∀ j ∈ JH, ⌊t j⌋₊ ∈ Finset.range (B + 1) := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (ht j hj').2))
  have hunit (m : ℕ) : (∑ j ∈ JH.filter (fun j => ⌊t j⌋₊ = m), w j) ≤
      1000000 * (1 + ((m : ℝ) + 1 / 2)) * M := by
    have hh := fixed_unit_high_regular_large_sieve hN v hv I a hP hn0 hnP
      (JH.filter (fun j => ⌊t j⌋₊ = m)) t (show 0 ≤ (m : ℝ) + 1 / 2 by positivity) (fun j hj => by
        obtain ⟨hjH, hfloor⟩ := Finset.mem_filter.mp hj
        obtain ⟨hjJ, ht10⟩ := Finset.mem_filter.mp hjH
        have hlo := Nat.floor_le (ht j hjJ).1
        have hhi := Nat.lt_floor_add_one (t j)
        rw [hfloor] at hlo hhi
        refine ⟨ht10.le, ?_⟩
        rw [abs_le]
        constructor <;> linarith) heig
    simpa only [w, M, mul_assoc] using hh
  have hhigh : (∑ j ∈ JH, w j) ≤ 1000000 * (T + 2) ^ 2 * M := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap w]
    calc
      _ ≤ ∑ m ∈ Finset.range (B + 1), 1000000 * (1 + ((m : ℝ) + 1 / 2)) * M :=
        Finset.sum_le_sum (fun m _ => hunit m)
      _ ≤ ∑ _m ∈ Finset.range (B + 1), 1000000 * (T + 2) * M := by
        apply Finset.sum_le_sum
        intro m hm
        have hmB : m ≤ B := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
        have hmBR : (m : ℝ) ≤ (B : ℝ) := by exact_mod_cast hmB
        have hmT : (m : ℝ) ≤ T := hmBR.trans (Nat.floor_le (by linarith : 0 ≤ T))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : 1 + ((m : ℝ) + 1 / 2) ≤ T + 2)
          (by norm_num)) hM
      _ = ((B : ℝ) + 1) * (1000000 * (T + 2) * M) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rfl
      _ ≤ (T + 2) * (1000000 * (T + 2) * M) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hh : (B : ℝ) ≤ T := Nat.floor_le (by linarith : 0 ≤ T)
        linarith
      _ = _ := by ring
  have hsplit : (∑ j ∈ JL, w j) + (∑ j ∈ JH, w j) = ∑ j ∈ J, w j := by
    simpa only [JL, JH, not_le] using Finset.sum_filter_add_sum_filter_not J (fun j => t j ≤ 10) w
  calc
    _ = (∑ j ∈ JL, w j) + (∑ j ∈ JH, w j) := hsplit.symm
    _ ≤ Real.exp 300000 * M + 1000000 * (T + 2) ^ 2 * M := add_le_add hlow hhigh
    _ = (Real.exp 300000 + 1000000 * (T + 2) ^ 2) * M := by ring
    _ ≤ (Real.exp 300000 * (1 + T) ^ 2) * M := mul_le_mul_of_nonneg_right (regular_frequency_budget hT) hM
    _ = _ := by dsimp [M]; ring

end

end Erdos287.SpectralProbe
