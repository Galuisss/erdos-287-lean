import Erdos287.FactorableUpper.RosserFourier

/-! The concrete finite family, its exact coefficient identity and total Fourier mass. -/

namespace Erdos287.FactorableUpper

noncomputable section

open Finset Chen.LinearSieve
open scoped Classical

attribute [local irreducible] sieveDimension M26

abbrev RosserFourierIndex (N : ℝ) [NeZero (codeModulus N)] :=
  Σ j : Fin (10 ^ 18 + 1),
    (Fin j.val → Fin (dyadicCount N)) × (RosserRow j.val → ZMod (codeModulus N))

def rosserFamilyCoefficient {N : ℝ} [NeZero (codeModulus N)] (D : ℝ)
    (t : RosserFourierIndex N) : ℂ :=
  (-1 : ℂ) ^ t.1.val * jointCoefficient rosserRowStart (rosserRowLength N D) t.2.2

def rosserFamilyWeight (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℕ) (D N : ℝ)
    [NeZero (codeModulus N)] (t : RosserFourierIndex N) : ArithmeticFunction ℂ :=
  rosserBoxComponent P hP z D N (fun i => t.2.1 i) t.2.2

theorem rosser_box_coefficients_total_l1_M26 (B : ℕ) {D N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (hD : 1 < D) (hDN : D ≤ N) :
    (∑ j : Fin (B + 1), ∑ _b : Fin j.val → Fin (dyadicCount N),
      ∑ m : RosserRow j.val → ZMod (codeModulus N),
        ‖jointCoefficient rosserRowStart (rosserRowLength N D) m‖) ≤
      (100 * Real.log N) ^ (4 * B) := by
  calc
    _ ≤ ∑ j : Fin (B + 1),
        (2 * Real.log N) ^ j.val * (15 * Real.log N) ^ (2 * j.val) := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      convert separated_box_family_l1_M26 (j := j.val) (ι := RosserRow j.val)
        hN rosserRowStart (rosserRowLength N D)
        (rosserRowLength_le_M26 hN hD hDN) (rosserRow_card_le j.val) using 1
      refine Finset.sum_congr (by ext b; simp) ?_
      intro b hb
      exact Finset.sum_congr (by ext m; simp) (fun m hm => rfl)
    _ = ∑ j ∈ range (B + 1), (2 * Real.log N) ^ j * (15 * Real.log N) ^ (2 * j) :=
      (Finset.sum_range (fun j : ℕ => (2 * Real.log N) ^ j *
        (15 * Real.log N) ^ (2 * j))).symm
    _ ≤ _ := totalFourier_budget B (one_le_log_of_M26_quarter_le hN)

theorem rosserFamilyCoefficient_l1_M26 {D N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (hD : 1 < D) (hDN : D ≤ N) :
    (∑ t : RosserFourierIndex N, ‖rosserFamilyCoefficient D t‖) ≤
      (100 * Real.log N) ^ (4 * 10 ^ 18) := by
  calc
    _ = ∑ j : Fin (10 ^ 18 + 1),
        ∑ _b : Fin j.val → Fin (dyadicCount N),
          ∑ m : RosserRow j.val → ZMod (codeModulus N),
            ‖jointCoefficient rosserRowStart (rosserRowLength N D) m‖ := by
      simp only [RosserFourierIndex, Fintype.sum_sigma, Fintype.sum_prod_type,
        rosserFamilyCoefficient, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    _ ≤ _ := rosser_box_coefficients_total_l1_M26 (10 ^ 18) hN hD hDN

theorem rosserArithmeticCoefficient_fourier_M26 (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (z : ℕ) (hz : ∀ p ∈ P, p < z) {D N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (hPN : ∀ p ∈ P, (p : ℝ) ≤ N) (hD : 1 < D) (hDN : D ≤ N)
    (hlen : ∀ ps ∈ rosserTerms P z true D, ps.length ≤ 10 ^ 18) (n : ℕ) :
    rosserArithmeticCoefficient P z true D n =
      ∑ t : RosserFourierIndex N, rosserFamilyCoefficient D t * rosserFamilyWeight P hP z D N t n := by
  rw [rosserArithmeticCoefficient_tuple_apply P z true D (10 ^ 18) hlen]
  simp only [BoundedPrimeTuple, RosserFourierIndex, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr (by ext j; simp) ?_
  intro j hj
  calc
    _ = (-1 : ℂ) ^ j.val * ∑ p : Fin j.val → P,
        if List.ofFn (fun i => (p i : ℕ)) ∈ rosserTerms P z true D then
          pointMass (∏ i, (p i : ℕ)) n else 0 := by
      rw [mul_sum]
      refine Finset.sum_congr (by ext p; simp) ?_
      intro p hp
      change (if List.ofFn (fun i => (p i : ℕ)) ∈ rosserTerms P z true D then _ else _) = _
      split_ifs <;> simp
    _ = (-1 : ℂ) ^ j.val * ∑ b : Fin j.val → Fin (dyadicCount N),
        ∑ m : RosserRow j.val → ZMod (codeModulus N),
          jointCoefficient rosserRowStart (rosserRowLength N D) m *
            rosserBoxComponent P hP z D N (fun i => b i) m n := by
      congr 1
      exact rosser_length_fourier_M26 P hP z hz hN hPN hD hDN (by omega) n
    _ = _ := by
      rw [mul_sum]
      refine Finset.sum_congr (by ext b; simp) ?_
      intro b hb
      rw [mul_sum]
      refine Finset.sum_congr (by ext m; simp) ?_
      intro m hm
      exact (mul_assoc _ _ _).symm

def largeRosserLevel (N : ℝ) : ℝ :=
  N ^ (DispersionExponents.sieveLevel - 1 / (10 : ℝ) ^ 7)

theorem largeRosserLevel_bounds_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    1 < largeRosserLevel N ∧ largeRosserLevel N ≤ N := by
  have hN1 : 1 < N := (by norm_num : (1 : ℝ) < 10 ^ 30).trans_le (encoding_scale_large_M26 hN)
  refine ⟨Real.one_lt_rpow hN1 (by norm_num [DispersionExponents.sieveLevel]), ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le hN1.le
    (by norm_num [DispersionExponents.sieveLevel])).trans_eq (Real.rpow_one N)

theorem rosserFamilyWeight_wellFactorable_M26 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℕ) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (hsmall : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) (t : RosserFourierIndex N) :
    DivisorWellFactorable (10 ^ 18) (N ^ (DispersionExponents.sieveLevel - 1 / (10 : ℝ) ^ 8))
      (rosserFamilyWeight P hP z (largeRosserLevel N) N t) :=
  (rosserBoxComponent_wellFactorable_M26 P hP z hN hsmall (fun i => t.2.1 i) t.2.2).mono_order
    (by have := t.1.isLt; omega)

end

end Erdos287.FactorableUpper
