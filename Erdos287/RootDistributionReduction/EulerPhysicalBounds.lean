import Erdos287.RootDistributionReduction.SchwartzEuler

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set
open scoped SchwartzMap FourierTransform ContDiff

theorem schwartzEuler_iteratedDeriv (f : 𝓢(ℝ, ℂ)) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (schwartzEuler f : ℝ → ℂ) x =
      -(((n + 1 : ℕ) : ℂ) * iteratedDeriv n (f : ℝ → ℂ) x +
        (x : ℂ) * iteratedDeriv (n + 1) (f : ℝ → ℂ) x) := by
  induction n generalizing x with
  | zero => simpa only [iteratedDeriv_zero, Nat.cast_one, one_mul, zero_add,
      iteratedDeriv_one] using schwartzEuler_apply f x
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hD (j : ℕ) : HasDerivAt (iteratedDeriv j (f : ℝ → ℂ))
        (iteratedDeriv (j + 1) (f : ℝ → ℂ) x) x := by
      simpa only [iteratedDeriv_succ] using
        (((f.smooth ⊤).differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j)) x).hasDerivAt
    have hd := (((hD n).const_mul ((n + 1 : ℕ) : ℂ)).add
      (((hasDerivAt_id x).ofReal_comp).mul (hD (n + 1)))).neg
    change HasDerivAt (fun y : ℝ ↦ -(((n + 1 : ℕ) : ℂ) * iteratedDeriv n (f : ℝ → ℂ) y +
      (y : ℂ) * iteratedDeriv (n + 1) (f : ℝ → ℂ) y)) _ x at hd
    rw [hd.deriv]
    simp only [id_eq]
    push_cast
    ring

theorem schwartzEuler_tsupport_subset (f : 𝓢(ℝ, ℂ)) :
    tsupport (schwartzEuler f : ℝ → ℂ) ⊆ tsupport (f : ℝ → ℂ) := by
  have hD : tsupport (schwartzEuler f : ℝ → ℂ) ⊆ tsupport (schwartzCoordMul f : ℝ → ℂ) := by
    change tsupport (-deriv (schwartzCoordMul f : ℝ → ℂ)) ⊆ _
    rw [tsupport_neg]
    exact tsupport_deriv_subset
  apply hD.trans
  rw [show (schwartzCoordMul f : ℝ → ℂ) = fun x : ℝ ↦ (x : ℂ) * f x from
    funext (schwartzCoordMul_apply f)]
  exact tsupport_mul_subset_right

theorem schwartzEuler_iterate_tsupport (f : 𝓢(ℝ, ℂ)) (j : ℕ) :
    tsupport ((schwartzEuler^[j]) f : ℝ → ℂ) ⊆ tsupport (f : ℝ → ℂ) := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (schwartzEuler_tsupport_subset _).trans ih

/-- The actual physical Euler iterates retain the support and an explicit
derivative budget, including the two extra derivatives used for decay. -/
theorem schwartzEuler_iterate_derivative_bound (f : 𝓢(ℝ, ℂ)) {K : ℝ} (hK : 1 ≤ K)
    (R : ℕ) (x : ℝ) (hx : |x| ≤ 5)
    (hf : ∀ n ≤ R, ‖iteratedDeriv n (f : ℝ → ℂ) x‖ ≤ K ^ n)
    (j n : ℕ) (hjn : n + j ≤ R) :
    ‖iteratedDeriv n ((schwartzEuler^[j]) f : ℝ → ℂ) x‖ ≤
      ((n + j + 6 : ℕ) : ℝ) ^ j * K ^ (n + j) := by
  induction j generalizing n with
  | zero => simpa only [Function.iterate_zero_apply, Nat.add_zero, pow_zero, one_mul] using hf n hjn
  | succ j ih =>
    have hB : (0 : ℝ) ≤ ((n + j + 7 : ℕ) : ℝ) := Nat.cast_nonneg _
    let T : ℝ := ((n + j + 7 : ℕ) : ℝ) ^ j * K ^ (n + j + 1)
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have h₁ : ‖iteratedDeriv n ((schwartzEuler^[j]) f : ℝ → ℂ) x‖ ≤ T := by
      apply (ih n (by omega)).trans
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show n + j + 6 ≤ n + j + 7 by omega)) j)
        (pow_le_pow_right₀ hK (by omega)) (by positivity) (pow_nonneg hB _)
    have h₂ : ‖iteratedDeriv (n + 1) ((schwartzEuler^[j]) f : ℝ → ℂ) x‖ ≤ T := by
      have he₁ : (n + 1) + j + 6 = n + j + 7 := by omega
      have he₂ : (n + 1) + j = n + j + 1 := by omega
      simpa only [he₁, he₂, T] using ih (n + 1) (by omega)
    rw [Function.iterate_succ_apply', schwartzEuler_iteratedDeriv, norm_neg]
    apply (norm_add_le _ _).trans
    have hmul₁ : ‖((n + 1 : ℕ) : ℂ) * iteratedDeriv n ((schwartzEuler^[j]) f : ℝ → ℂ) x‖ ≤
        ((n + 1 : ℕ) : ℝ) * T := by
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)
    have hmul₂ : ‖(x : ℂ) * iteratedDeriv (n + 1) ((schwartzEuler^[j]) f : ℝ → ℂ) x‖ ≤ 5 * T := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hx h₂ (norm_nonneg _) (by norm_num)
    apply (add_le_add hmul₁ hmul₂).trans
    calc
      _ = (((n + 6 : ℕ) : ℝ)) * T := by push_cast; ring
      _ ≤ (((n + j + 7 : ℕ) : ℝ)) * T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show n + 6 ≤ n + j + 7 by omega)) hT
      _ = _ := by
        have he₁ : n + (j + 1) + 6 = n + j + 7 := by omega
        have he₂ : n + (j + 1) = n + j + 1 := by omega
        rw [he₁, he₂, pow_succ]
        dsimp [T]
        ring

end

end Erdos287.PairPrimeMoment
