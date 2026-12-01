import Erdos287.AffineDivisorMean.CoefficientCost

/-! Explicit two-column divisor weights, with the outer variables still averaged. -/

namespace Erdos287.AffineDivisorMean

open scoped Classical

structure AffineColumn (ι : Type*) where
  lower : ℕ
  length : ℕ
  support : Finset ℕ
  slope : ι → ℕ
  intercept : ι → ℤ

noncomputable def AffineColumn.weight {ι : Type*} (C : AffineColumn ι) (J : Finset ι)
    (n : ℕ) : ℝ := ∏ j ∈ J, ((affineNat (C.slope j) (C.intercept j) n).divisors.card : ℝ)

theorem AffineColumn.weight_nonneg {ι : Type*} (C : AffineColumn ι) (J : Finset ι) (n : ℕ) :
    0 ≤ C.weight J n := Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem sum_divisor_pow_div_sq (r L U : ℕ) (hL : 0 < L) {X : ℝ}
    (hX : 1 ≤ X) (hU : (U : ℝ) ≤ X) :
    (∑ s ∈ Finset.Icc L U, (s.divisors.card : ℝ) ^ r / (s : ℝ) ^ 2) ≤
      ((U : ℝ) / (L : ℝ) ^ 2) * (1 + Real.log X) ^ (2 ^ r) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  calc
    _ ≤ ∑ s ∈ Finset.Icc L U, (s.divisors.card : ℝ) ^ r / (L : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro s hs
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ hLpos.le (by exact_mod_cast (Finset.mem_Icc.mp hs).1) 2
    _ ≤ ∑ s ∈ Finset.Icc 1 U, (s.divisors.card : ℝ) ^ r / (L : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
        (fun _ _ _ => by positivity)
    _ = (∑ s ∈ Finset.Icc 1 U, (s.divisors.card : ℝ) ^ r) / (L : ℝ) ^ 2 := (Finset.sum_div _ _ _).symm
    _ ≤ ((U : ℝ) * (1 + Real.log X) ^ (2 ^ r)) / (L : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (sum_divisor_pow_log_scale r U hX hU) (by positivity)
    _ = _ := by ring

theorem two_column_sum_of_column_bounds {ι : Type*}
    (C : Bool → ℕ → ℕ → AffineColumn ι) (W : Bool → ℕ → ℕ → ℕ → ℝ) (M L U D H t : ℕ) (K : ℝ)
    {X V : ℝ} (hL : 0 < L) (hV : 0 ≤ V) (hX : 1 ≤ X)
    (hM : (M : ℝ) ≤ X) (hU : (U : ℝ) ≤ X) (hK : 0 ≤ K)
    (hW : ∀ b u s n, 0 ≤ W b u s n)
    (hcolumn : ∀ b u s, u ∈ Finset.Icc 1 M → s ∈ Finset.Icc L U →
      (∑ n ∈ (C b u s).support, W b u s n ^ H) ≤
        K * (8 * V / s) * ((D : ℝ) * u.divisors.card * s.divisors.card) ^ t) :
    (∑ u ∈ Finset.Icc 1 M, ∑ s ∈ Finset.Icc L U,
      ∑ n₁ ∈ (C false u s).support, ∑ n₂ ∈ (C true u s).support,
        ((u.divisors.card : ℝ) * s.divisors.card * W false u s n₁ * W true u s n₂) ^ H) ≤
      (64 * V ^ 2 * K ^ 2 * (D : ℝ) ^ (2 * t)) *
        (((M : ℝ) * U) / (L : ℝ) ^ 2) * (1 + Real.log X) ^ (2 * 2 ^ (H + 2 * t)) := by
  let p := H + 2 * t
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX
  have hlocal (u s : ℕ) (hu : u ∈ Finset.Icc 1 M) (hs : s ∈ Finset.Icc L U) :
      (∑ n₁ ∈ (C false u s).support, ∑ n₂ ∈ (C true u s).support,
        ((u.divisors.card : ℝ) * s.divisors.card * W false u s n₁ * W true u s n₂) ^ H) ≤
      (64 * V ^ 2 * K ^ 2 * (D : ℝ) ^ (2 * t)) *
        ((u.divisors.card : ℝ) ^ p * (s.divisors.card : ℝ) ^ p / (s : ℝ) ^ 2) := by
    have hsp : (0 : ℝ) < s := by exact_mod_cast lt_of_lt_of_le hL (Finset.mem_Icc.mp hs).1
    let Z := ((D : ℝ) * u.divisors.card * s.divisors.card) ^ t
    have hZ : 0 ≤ Z := by dsimp [Z]; positivity
    have hsum0 (b : Bool) : 0 ≤ ∑ n ∈ (C b u s).support, W b u s n ^ H := by
      apply Finset.sum_nonneg
      intro n _hn
      exact pow_nonneg (hW b u s n) _
    calc
      _ = (u.divisors.card : ℝ) ^ H * (s.divisors.card : ℝ) ^ H *
          ((∑ n ∈ (C false u s).support, W false u s n ^ H) *
            (∑ n ∈ (C true u s).support, W true u s n ^ H)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n₁ _h₁
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n₂ _h₂
        simp only [mul_pow]
        ring
      _ ≤ (u.divisors.card : ℝ) ^ H * (s.divisors.card : ℝ) ^ H *
          ((K * (8 * V / s) * Z) * (K * (8 * V / s) * Z)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (hcolumn false u s hu hs) (hcolumn true u s hu hs) (hsum0 true) (by positivity)
      _ = _ := by
        dsimp [Z, p]
        rw [show 2 * t = t * 2 by omega, pow_add, pow_add]
        simp only [mul_pow, pow_mul]
        ring
  let F := 64 * V ^ 2 * K ^ 2 * (D : ℝ) ^ (2 * t)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have houterM := sum_divisor_pow_log_scale p M hX hM
  have houterS := sum_divisor_pow_div_sq p L U hL hX hU
  have hsumS0 : 0 ≤ ∑ s ∈ Finset.Icc L U, (s.divisors.card : ℝ) ^ p / (s : ℝ) ^ 2 := Finset.sum_nonneg (fun s _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _))
  calc
    _ ≤ ∑ u ∈ Finset.Icc 1 M, ∑ s ∈ Finset.Icc L U,
        F * ((u.divisors.card : ℝ) ^ p * (s.divisors.card : ℝ) ^ p / (s : ℝ) ^ 2) := by
      apply Finset.sum_le_sum
      intro u hu
      exact Finset.sum_le_sum fun s hs => hlocal u s hu hs
    _ = F * ((∑ u ∈ Finset.Icc 1 M, (u.divisors.card : ℝ) ^ p) *
        (∑ s ∈ Finset.Icc L U, (s.divisors.card : ℝ) ^ p / (s : ℝ) ^ 2)) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _hu
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _hs
      ring
    _ ≤ F * (((M : ℝ) * (1 + Real.log X) ^ (2 ^ p)) *
        (((U : ℝ) / (L : ℝ) ^ 2) * (1 + Real.log X) ^ (2 ^ p))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul houterM houterS hsumS0 (by positivity)) hF
    _ = _ := by
      dsimp [F]
      rw [show 2 * 2 ^ p = 2 ^ p + 2 ^ p by omega, pow_add]
      ring


/-- The actual fourfold divisor-weight sum underlying B5, before the common-start absorption. -/
theorem two_column_divisor_mean {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    (C : Bool → ℕ → ℕ → AffineColumn ι) (M L U D m H : ℕ)
    {X α V : ℝ} (hX : 2 ≤ X) (hα : 0 < α) (hα' : α ≤ 1) (hm : 4 / α < (m : ℝ))
    (hL : 0 < L) (hV : 0 ≤ V) (hM : (M : ℝ) ≤ X) (hU : (U : ℝ) ≤ X)
    (hinterval : ∀ b u s, u ∈ Finset.Icc 1 M → s ∈ Finset.Icc L U →
      (C b u s).support ⊆ Finset.Ioc (C b u s).lower ((C b u s).lower + (C b u s).length))
    (hdensity : ∀ b u s, u ∈ Finset.Icc 1 M → s ∈ Finset.Icc L U → X ^ α ≤ (C b u s).length)
    (hlength : ∀ b u s, u ∈ Finset.Icc 1 M → s ∈ Finset.Icc L U →
      ((C b u s).length : ℝ) ≤ 8 * V / s)
    (hslope : ∀ b u s, u ∈ Finset.Icc 1 M → s ∈ Finset.Icc L U → ∀ j ∈ J,
      0 < (C b u s).slope j ∧
        ∃ c : ℕ, 0 < c ∧ c ≤ D ∧ (C b u s).slope j ∣ c * u * s)
    (hpositive : ∀ b u s, u ∈ Finset.Icc 1 M → s ∈ Finset.Icc L U →
      ∀ j ∈ J, ∀ n ∈ (C b u s).support, 0 < ((C b u s).slope j : ℤ) * n + (C b u s).intercept j)
    (hupper : ∀ b u s, u ∈ Finset.Icc 1 M → s ∈ Finset.Icc L U →
      ∀ j ∈ J, ∀ n ∈ (C b u s).support,
        ((((C b u s).slope j : ℤ) * n + (C b u s).intercept j : ℤ) : ℝ) ≤ X) :
    let t := (m * (H * J.card) + 1) * J.card
    let p := H + 2 * t
    let K := (2 : ℝ) ^ (1 + 4 * (H * J.card : ℕ) / α) *
      (1 + Real.log X) ^ (2 ^ (m * (H * J.card)))
    (∑ u ∈ Finset.Icc 1 M, ∑ s ∈ Finset.Icc L U,
      ∑ n₁ ∈ (C false u s).support, ∑ n₂ ∈ (C true u s).support,
        ((u.divisors.card : ℝ) * s.divisors.card * (C false u s).weight J n₁ * (C true u s).weight J n₂) ^ H) ≤
      (64 * V ^ 2 * K ^ 2 * (D : ℝ) ^ (2 * t)) *
        (((M : ℝ) * U) / (L : ℝ) ^ 2) * (1 + Real.log X) ^ (2 * 2 ^ p) := by
  dsimp only
  let t := (m * (H * J.card) + 1) * J.card
  let p := H + 2 * t
  let K := (2 : ℝ) ^ (1 + 4 * (H * J.card : ℕ) / α) *
    (1 + Real.log X) ^ (2 ^ (m * (H * J.card)))
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith : 1 ≤ X)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hcolumn (b : Bool) (u s : ℕ) (hu : u ∈ Finset.Icc 1 M) (hs : s ∈ Finset.Icc L U) :
      (∑ n ∈ (C b u s).support, (C b u s).weight J n ^ H) ≤
        K * (8 * V / s) * ((D : ℝ) * u.divisors.card * s.divisors.card) ^ t := by
    have hup : 0 < u := (Finset.mem_Icc.mp hu).1
    have hsp : 0 < s := lt_of_lt_of_le hL (Finset.mem_Icc.mp hs).1
    have hh := affine_column_moment_uniform J hJ (C b u s).slope (C b u s).intercept
      (fun j hj => (hslope b u s hu hs j hj).1) (C b u s).support (C b u s).lower (C b u s).length m H
      hX hα hα' hm (hinterval b u s hu hs) (hpositive b u s hu hs) (hupper b u s hu hs)
      (hdensity b u s hu hs) (by positivity)
      (fun j hj => slope_divisor_cost _ D u s (hslope b u s hu hs j hj).1 hup hsp (hslope b u s hu hs j hj).2)
    have heq : (∑ n ∈ (C b u s).support, (C b u s).weight J n ^ H) =
        ∑ n ∈ (C b u s).support, ∏ j ∈ J,
          ((affineNat ((C b u s).slope j) ((C b u s).intercept j) n).divisors.card : ℝ) ^ H := by
      simp only [AffineColumn.weight, Finset.prod_pow]
    rw [heq]
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlength b u s hu hs) hK) (by positivity))
  exact two_column_sum_of_column_bounds C (fun b u s n => (C b u s).weight J n) M L U D H t K hL hV
    (by linarith : 1 ≤ X) hM hU hK (fun b u s n => AffineColumn.weight_nonneg (C b u s) J n) hcolumn

end Erdos287.AffineDivisorMean
