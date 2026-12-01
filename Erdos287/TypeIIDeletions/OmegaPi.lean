import Erdos287.TypeIIDeletions.OmegaArithmetic

namespace Erdos287.TypeIIDeletions

open scoped Classical

noncomputable def squarefreeLabelTuples {κ : Type*} [Fintype κ] (N : κ → ℕ) : Finset (κ → ℕ) :=
  Fintype.piFinset fun r => squarefreeDivisors (N r)

noncomputable def largeOmegaLabelTuples {κ : Type*} [Fintype κ] (N : κ → ℕ) (T : ℝ) :
    Finset (κ → ℕ) :=
  (squarefreeLabelTuples N).filter fun d => ∃ r, T < (omega (d r) : ℝ)

theorem squarefree_divisor_power_sum (N H : ℕ) :
    (∑ d ∈ squarefreeDivisors N, (d.divisors.card : ℝ) ^ H) ≤
      (N.divisors.card : ℝ) ^ (H + 1) := by
  have hh := divisor_coefficient_sum N H (fun d => ((d.divisors.card : ℝ) ^ H : ℂ))
    (by intro d hd; simp)
  simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs, Nat.abs_cast] using hh

theorem subtuple_coefficient_sum {κ : Type*} [Fintype κ]
    (N : κ → ℕ) (J : ℕ) (L : Finset (κ → ℕ))
    (hL : L ⊆ squarefreeLabelTuples N) (c : (κ → ℕ) → ℂ)
    (hc : ∀ d ∈ L, ‖c d‖ ≤ ∏ r, ((d r).divisors.card : ℝ) ^ J) :
    (∑ d ∈ L, ‖c d‖) ≤ (∏ r, ((N r).divisors.card : ℝ)) ^ (J + 1) := by
  calc
    _ ≤ ∑ d ∈ L, ∏ r, ((d r).divisors.card : ℝ) ^ J := Finset.sum_le_sum hc
    _ ≤ ∑ d ∈ squarefreeLabelTuples N, ∏ r, ((d r).divisors.card : ℝ) ^ J :=
      Finset.sum_le_sum_of_subset_of_nonneg hL
        (fun _ _ _ => Finset.prod_nonneg (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _))
    _ = ∏ r, ∑ d ∈ squarefreeDivisors (N r), (d.divisors.card : ℝ) ^ J := by
      rw [Finset.prod_univ_sum]
      rfl
    _ ≤ ∏ r, ((N r).divisors.card : ℝ) ^ (J + 1) :=
      Finset.prod_le_prod₀ (fun r _ => Finset.sum_nonneg
        (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)) (fun r _ => squarefree_divisor_power_sum (N r) J)
    _ = _ := by rw [Finset.prod_pow]

theorem large_omega_tuple_coefficient_sum {κ : Type*} [Fintype κ]
    (N : κ → ℕ) (J : ℕ) (T : ℝ) (c : (κ → ℕ) → ℂ)
    (hc : ∀ d ∈ squarefreeLabelTuples N, ‖c d‖ ≤ ∏ r, ((d r).divisors.card : ℝ) ^ J) :
    (∑ d ∈ largeOmegaLabelTuples N T, ‖c d‖) ≤
      Real.exp (-T) * (∏ r, ((N r).divisors.card : ℝ)) ^ (J + 3) := by
  have hpoint (d : κ → ℕ) (hd : d ∈ largeOmegaLabelTuples N T) :
      ‖c d‖ ≤ Real.exp (-T) * ∏ r, ((d r).divisors.card : ℝ) ^ (J + 2) := by
    have hs := (Finset.mem_filter.mp hd).1
    obtain ⟨r₀, hr₀⟩ := (Finset.mem_filter.mp hd).2
    have hd0 (r : κ) : d r ≠ 0 := by
      have hh := (Nat.mem_divisors.mp (Finset.mem_filter.mp
        (Fintype.mem_piFinset.mp hs r)).1)
      intro hzero
      rw [hzero, zero_dvd_iff] at hh
      exact hh.2 hh.1
    have hT : T ≤ ∑ r, (omega (d r) : ℝ) := hr₀.le.trans
      (Finset.single_le_sum (fun r _ => show (0 : ℝ) ≤ omega (d r) from Nat.cast_nonneg _)
        (Finset.mem_univ r₀))
    have he : Real.exp T ≤ ∏ r, ((d r).divisors.card : ℝ) ^ 2 := by
      calc
        _ ≤ Real.exp (∑ r, (omega (d r) : ℝ)) := Real.exp_le_exp.mpr hT
        _ = ∏ r, Real.exp (omega (d r) : ℝ) := Real.exp_sum _ _
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _)
          (fun r _ => exp_omega_le_divisor_sq (d r) (hd0 r))
    calc
      _ = Real.exp (-T) * (Real.exp T * ‖c d‖) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-T) * ((∏ r, ((d r).divisors.card : ℝ) ^ 2) *
          ∏ r, ((d r).divisors.card : ℝ) ^ J) :=
        mul_le_mul_of_nonneg_left (mul_le_mul he (hc d hs) (norm_nonneg _)
          (Finset.prod_nonneg (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _))) (Real.exp_nonneg _)
      _ = _ := by
        rw [← Finset.prod_mul_distrib]
        congr 1
        apply Finset.prod_congr rfl
        intro r hr
        rw [← pow_add, Nat.add_comm 2 J]
  calc
    _ ≤ ∑ d ∈ largeOmegaLabelTuples N T, Real.exp (-T) *
        ∏ r, ((d r).divisors.card : ℝ) ^ (J + 2) := Finset.sum_le_sum hpoint
    _ ≤ ∑ d ∈ squarefreeLabelTuples N, Real.exp (-T) *
        ∏ r, ((d r).divisors.card : ℝ) ^ (J + 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => mul_nonneg (Real.exp_nonneg _)
          (Finset.prod_nonneg (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)))
    _ = Real.exp (-T) * ∏ r, ∑ d ∈ squarefreeDivisors (N r),
        (d.divisors.card : ℝ) ^ (J + 2) := by
      rw [← Finset.mul_sum, Finset.prod_univ_sum]
      rfl
    _ ≤ Real.exp (-T) * ∏ r, ((N r).divisors.card : ℝ) ^ (J + 3) :=
      mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun r _ => Finset.sum_nonneg (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _))
        (fun r _ => by simpa only [show J + 2 + 1 = J + 3 by omega] using
          squarefree_divisor_power_sum (N r) (J + 2))) (Real.exp_nonneg _)
    _ = _ := by rw [Finset.prod_pow]

theorem large_omega_subtuple_coefficient_sum {κ : Type*} [Fintype κ]
    (N : κ → ℕ) (J : ℕ) (T : ℝ) (L : Finset (κ → ℕ))
    (hL : L ⊆ squarefreeLabelTuples N) (c : (κ → ℕ) → ℂ)
    (hc : ∀ d ∈ L, ‖c d‖ ≤ ∏ r, ((d r).divisors.card : ℝ) ^ J) :
    (∑ d ∈ L.filter (fun d => ∃ r, T < (omega (d r) : ℝ)), ‖c d‖) ≤
      Real.exp (-T) * (∏ r, ((N r).divisors.card : ℝ)) ^ (J + 3) := by
  let c' := fun d => if d ∈ L then c d else 0
  have hc' : ∀ d ∈ squarefreeLabelTuples N, ‖c' d‖ ≤
      ∏ r, ((d r).divisors.card : ℝ) ^ J := by
    intro d hd
    by_cases hdL : d ∈ L
    · simpa only [c', hdL, ite_true] using hc d hdL
    · simp only [c', hdL, ite_false, norm_zero]
      exact Finset.prod_nonneg (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)
  have hs : L.filter (fun d => ∃ r, T < (omega (d r) : ℝ)) ⊆ largeOmegaLabelTuples N T := by
    intro d hd
    exact Finset.mem_filter.mpr ⟨hL (Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2⟩
  calc
    _ = ∑ d ∈ L.filter (fun d => ∃ r, T < (omega (d r) : ℝ)), ‖c' d‖ := by
      apply Finset.sum_congr rfl
      intro d hd
      simp only [c', (Finset.mem_filter.mp hd).1, ite_true]
    _ ≤ ∑ d ∈ largeOmegaLabelTuples N T, ‖c' d‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)
    _ ≤ _ := large_omega_tuple_coefficient_sum N J T c' hc'

end Erdos287.TypeIIDeletions
