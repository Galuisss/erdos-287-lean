import Erdos287.ClassicalDI.SharedShort.UnitZero.LabelBudget
import Erdos287.RootDistributionReduction.HBEnvelope
import Erdos287.AffineDivisorMean.CoefficientCost

namespace Erdos287.ClassicalDI.SharedShort.UnitZero
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- The actual finite column retains its divisor moment before common-scale payment. -/
theorem column_square_mass_le (C : Finset ℕ) (X J : ℕ) (K : ℝ)
    (_hK : 0 ≤ K) (hC : C ⊆ Icc 1 X) (a : ℕ → ℂ)
    (ha : ∀ n ∈ C, ‖a n‖ ≤ K * (n.divisors.card : ℝ) ^ J) :
    (∑ n ∈ C, ‖a n‖ ^ 2) ≤
      K ^ 2 * X * (1 + Real.log X) ^ (2 ^ (2 * J)) := by
  calc
    _ ≤ ∑ n ∈ C, K ^ 2 * (n.divisors.card : ℝ) ^ (2 * J) := by
      apply sum_le_sum
      intro n hn
      have hh := pow_le_pow_left₀ (norm_nonneg (a n)) (ha n hn) 2
      simpa only [mul_pow, ← pow_mul, Nat.mul_comm J 2] using hh
    _ ≤ ∑ n ∈ Icc 1 X, K ^ 2 * (n.divisors.card : ℝ) ^ (2 * J) :=
      sum_le_sum_of_subset_of_nonneg hC (fun _ _ _ => by positivity)
    _ = K ^ 2 * ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) ^ (2 * J) := (mul_sum _ _ _).symm
    _ ≤ _ := by
      have hh := AffineDivisorMean.sum_divisor_pow_log_scale (2 * J) X
        (show 1 ≤ max 1 (X : ℝ) from le_max_left _ _) (le_max_right 1 (X : ℝ))
      by_cases hX : X = 0
      · subst X; simp
      · have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hX
        rw [max_eq_right hX1] at hh
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (sq_nonneg K)

private theorem double_order_degree {J : ℕ} (hJ : J ≤ sieveDimension) :
    2 ^ (2 * J) ≤ 2 ^ (sieveDimension ^ 8) := by
  apply Nat.pow_le_pow_right (by decide)
  have hk := Threshold.dimension_ge_26
  have hsq : 2 * sieveDimension ≤ sieveDimension ^ 2 := by nlinarith only [hk]
  exact (Nat.mul_le_mul_left 2 hJ).trans
    (hsq.trans (Nat.pow_le_pow_right sieveDimension_pos (by decide : 2 ≤ 8)))

/-- Original outer squarefree WF column on its actual dyadic carrier. -/
theorem squarefree_outer_mass_M0 {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (g : ArithmeticFunction ℂ) (J : ℕ) (hJ : J ≤ sieveDimension)
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ J)
    (C : Finset ℕ) (S : ℕ) (hS : 0 < S) (hC : C ⊆ Ico S (2 * S))
    (hSN : ((2 * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ s ∈ C, ‖squarefreeArithmeticFactor g s‖ ^ 2) ≤
      2 * S * Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) := by
  have hsub : C ⊆ Icc 1 (2 * S) := by
    intro s hs
    have hh := mem_Ico.mp (hC hs)
    exact mem_Icc.mpr ⟨hS.trans_le hh.1, hh.2.le⟩
  have hm := column_square_mass_le C (2 * S) J 1 (by norm_num) hsub
    (fun s => squarefreeArithmeticFactor g s)
    (fun s hs => by simpa only [one_mul] using (squarefreeArithmeticFactor_norm g s).trans (hg s))
  have hp := source_divisor_polylog_M0 hN (2 * S) (2 ^ (2 * J)) hSN (double_order_degree hJ)
  norm_num only [one_pow, one_mul] at hm
  exact hm.trans (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (2 * S)))

/-- Original HB long column: its convolution and both logarithmic costs are explicit. -/
theorem hb_left_outer_mass_M0 {N M : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hM : 0 ≤ M) (HU j B : ℕ) (hB : 0 < B) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors HU j).length B)
    (selection : Finset (Fin (HeathBrown.factors HU j).length))
    (U : Finset ℕ) (hU : ∀ u ∈ U, 0 < u ∧ (u : ℝ) ≤ 4 * M)
    (hMN : 4 * M ≤ N ^ (3 : ℕ)) (hBN : ((2 * B : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ u ∈ U, ‖(hbBoxLeft HU j box selection u : ℂ)‖ ^ 2) ≤
      2 * M * Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) := by
  let X := ⌊4 * M⌋₊
  have hsub : U ⊆ Icc 1 X := by
    intro u hu
    exact mem_Icc.mpr ⟨(hU u hu).1, Nat.le_floor (hU u hu).2⟩
  have hX : (X : ℝ) ≤ 4 * M := Nat.floor_le (by positivity)
  have hXN := hX.trans hMN
  have hK : 0 ≤ (1 + Real.log (2 * (B : ℝ))) ^ 8 := by positivity
  have hm := column_square_mass_le U X 8 ((1 + Real.log (2 * (B : ℝ))) ^ 8) hK hsub
    (fun u => (hbBoxLeft HU j box selection u : ℂ)) (fun u hu => by
      simpa only [hbBoxLeft, Complex.norm_real, Real.norm_eq_abs] using
        hb_box_convolution_abs_bound HU j B hB hj hj4 box hbox selection u)
  have hk : 16 + 2 ^ (2 * 8) + 0 + 0 + 0 ≤ 2 ^ (sieveDimension ^ 8) := by
    apply (by norm_num : (16 + 2 ^ (2 * 8) + 0 + 0 + 0 : ℕ) ≤ 2 ^ 17).trans
    apply Nat.pow_le_pow_right (by decide)
    have hh := Threshold.dimension_ge_26
    exact (by omega : 17 ≤ sieveDimension).trans (Nat.le_self_pow (by decide) _)
  have hlog2 : Real.log 2 ≤ (2 : ℝ) ^ (sieveDimension ^ 8) := by
    have hh : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact hh.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hOne : ((1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ) := by
    simp only [Nat.cast_one]
    exact one_le_pow₀ (Deletion.Generic.one_lt_of_M26_quarter_le hN).le
  have hp := source_five_polylogs_prefactor_M0 (C := 2) hN (by norm_num) hlog2
    (2 * B) X 1 1 1 16 (2 ^ (2 * 8)) 0 0 0 hBN hXN hOne hOne hOne hk
  simp only [pow_zero, mul_one, Nat.cast_mul, Nat.cast_ofNat] at hp
  calc
    _ ≤ ((1 + Real.log (2 * (B : ℝ))) ^ 8) ^ 2 * (4 * M) *
        (1 + Real.log X) ^ (2 ^ (2 * 8)) := by
      apply hm.trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by positivity)) (by positivity)
    _ = 2 * M * (2 * (1 + Real.log (2 * (B : ℝ))) ^ 16 *
        (1 + Real.log X) ^ (2 ^ (2 * 8))) := by
      rw [← pow_mul]
      change (1 + Real.log (2 * (B : ℝ))) ^ 16 * (4 * M) *
        (1 + Real.log X) ^ (2 ^ (2 * 8)) =
          2 * M * (2 * (1 + Real.log (2 * (B : ℝ))) ^ 16 *
            (1 + Real.log X) ^ (2 ^ (2 * 8)))
      generalize (1 + Real.log (2 * (B : ℝ))) ^ (16 : ℕ) = C₀
      generalize (1 + Real.log X) ^ (2 ^ (2 * 8)) = D₀
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

end
end Erdos287.ClassicalDI.SharedShort.UnitZero
