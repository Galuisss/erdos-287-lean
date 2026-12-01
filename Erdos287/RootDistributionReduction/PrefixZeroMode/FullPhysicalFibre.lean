import Erdos287.RootDistributionReduction.PrefixZeroMode.LargePhysicalClassMax
import Erdos287.RootDistributionReduction.PrefixZeroMode.HBRawUniform

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical

theorem fibre_cost_mono (A B R J : ℕ) (hB : 0 < B) :
    ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ (J + 2) *
      (1 + Real.log R) ^ (2 ^ J) ≤
      ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ (2 * J + 3) *
        (1 + Real.log R) ^ (2 ^ (J + 1)) := by
  have hτ : (1 : ℝ) ≤ B.divisors.card := by
    exact_mod_cast one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hB.ne'⟩
  have hlog : 1 ≤ 1 + Real.log (R : ℝ) := by
    by_cases hR : R = 0
    · simp only [hR, Nat.cast_zero, Real.log_zero, add_zero, le_refl]
    · have hh := Real.log_nonneg (show (1 : ℝ) ≤ R by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hR)
      linarith only [hh]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hτ (by omega)) (by positivity))
    (pow_le_pow_right₀ hlog (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : J ≤ J + 1)))
    (by positivity) (by positivity)

theorem hbRaw_physical_class_max_full_fibre_bound {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {v V : ℝ}
    (hv : 1000000000000000000000000 ≤ v)
    (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val)
    (H : ℕ) (hHpos : 0 < H) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (A B R J r rPhi : ℕ) (hA : 0 < A) (hB : 0 < B)
    {K : ℝ} (hK : 0 ≤ K)
    (hβ : ∀ n ∈ Icc 1 ⌊2 * V⌋₊, ‖hbRawShortColumn U j a box selection n‖ ≤ K)
    {w longScale : ℝ} (hw : 0 < w) (hscale : 0 ≤ longScale) (L Rwindow : ℝ) :
    (∑ t ∈ Icc 1 R, (t.divisors.card : ℝ) ^ J / (Nat.lcm (A * t) B : ℝ) *
      physicalProductRatioClassMax rPhi r ⌊2 * V⌋₊ w L Rwindow w L Rwindow longScale
        (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection) (A * t) B) ≤
      ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ (2 * J + 3) *
        (1 + Real.log R) ^ (2 ^ (J + 1)) *
          (45 * (V ^ 2 * Real.exp (-Real.sqrt v / 2)) +
            5 * (K * K) * (2 * (⌊2 * V⌋₊ : ℝ) ^ 2 / H + ⌊2 * V⌋₊)) := by
  let F := fun t : ℕ ↦ (t.divisors.card : ℝ) ^ J / (Nat.lcm (A * t) B : ℝ) *
    physicalProductRatioClassMax rPhi r ⌊2 * V⌋₊ w L Rwindow w L Rwindow longScale
      (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection) (A * t) B
  have hsmall := hbRaw_physical_class_max_small_fibre_bound hk U j a box selection e hmax hv
    hVlower hVupper hprod hbox H hH A B R J r rPhi hA hB hw hw hscale L Rwindow L Rwindow
  have hlarge := physical_class_max_large_fibre_bound A B R J ⌊2 * V⌋₊ r rPhi hA hB
    ((Icc 1 R).filter (fun t : ℕ ↦ ¬ Nat.gcd (A * t) B ≤ H)) (filter_subset _ _)
    (by exact_mod_cast hHpos : (0 : ℝ) < H)
    (fun t ht ↦ by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge (mem_filter.mp ht).2)))
    (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection)
    hK hK hβ hβ w L Rwindow w L Rwindow longScale
  have hcost := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (fibre_cost_mono A B R J hB) (by norm_num : (0 : ℝ) ≤ 5))
      (mul_nonneg hK hK)) (by positivity : 0 ≤ 2 * (⌊2 * V⌋₊ : ℝ) ^ 2 / H + ⌊2 * V⌋₊)
  have hlarge' := hlarge.trans (by simpa only [mul_assoc] using hcost)
  have hsplit : (∑ t ∈ Icc 1 R, F t) =
      (∑ t ∈ (Icc 1 R).filter (fun t : ℕ ↦ Nat.gcd (A * t) B ≤ H), F t) +
      (∑ t ∈ (Icc 1 R).filter (fun t : ℕ ↦ ¬ Nat.gcd (A * t) B ≤ H), F t) := by
    simp only [sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    by_cases hh : Nat.gcd (A * t) B ≤ H <;> simp only [hh, not_true_eq_false,
      not_false_eq_true, ite_true, ite_false, add_zero, zero_add]
  change (∑ t ∈ Icc 1 R, F t) ≤ _
  rw [hsplit]
  apply (add_le_add hsmall hlarge').trans_eq
  ring

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem hbRaw_physical_class_max_full_fibre_M26 {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {N V : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hVlower : Real.exp (Real.log N / 15) ≤ V) (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val)
    (hVN : 2 * V ≤ N ^ (3 : ℕ)) (H : ℕ) (hHpos : 0 < H)
    (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt (Real.log N)))
    (A B R J r rPhi : ℕ) (hA : 0 < A) (hB : 0 < B)
    {w longScale : ℝ} (hw : 0 < w) (hscale : 0 ≤ longScale) (L Rwindow : ℝ) :
    (∑ t ∈ Icc 1 R, (t.divisors.card : ℝ) ^ J / (Nat.lcm (A * t) B : ℝ) *
      physicalProductRatioClassMax rPhi r ⌊2 * V⌋₊ w L Rwindow w L Rwindow longScale
        (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection) (A * t) B) ≤
      ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ (2 * J + 3) *
        (1 + Real.log R) ^ (2 ^ (J + 1)) *
          (45 * (V ^ 2 * Real.exp (-Real.sqrt (Real.log N) / 2)) +
            5 * N ^ (4 / (10 : ℝ) ^ 18) *
              (2 * (⌊2 * V⌋₊ : ℝ) ^ 2 / H + ⌊2 * V⌋₊)) := by
  have hv : (10 : ℝ) ^ 24 ≤ Real.log N := by
    apply (by norm_num : (10 : ℝ) ^ 24 ≤ (2 : ℝ) ^ (128 : ℕ)).trans
    exact two_pow_le_log_of_M26_quarter_le (by have hh := threshold_exponent_ge_1024; omega) hN
  have hN0 := pos_of_M26_quarter_le hN
  have hV0 : 0 ≤ 2 * V := by linarith only [(Real.exp_pos (Real.log N / 15)).trans_le hVlower]
  have hvraw : 1000000000000000000000000 ≤ Real.log N := by convert hv using 1 <;> norm_num
  have hh := hbRaw_physical_class_max_full_fibre_bound hk U j a box selection e hmax hvraw hVlower hVupper
    hprod hbox H hHpos hH A B R J r rPhi hA hB (by positivity : 0 ≤ N ^ (2 / (10 : ℝ) ^ 18))
    (fun n hn ↦ hbRawShortColumn_uniform_M26 hk U j a box selection e hmax hN hVupper hprod n
      (mem_Icc.mp hn).1 ((by exact_mod_cast (mem_Icc.mp hn).2 : (n : ℝ) ≤ ⌊2 * V⌋₊).trans
        ((Nat.floor_le hV0).trans hVN))) hw hscale L Rwindow
  rw [← Real.rpow_add (pos_of_M26_quarter_le hN),
    show (2 : ℝ) / 10 ^ 18 + 2 / 10 ^ 18 = 4 / 10 ^ 18 by ring] at hh
  exact hh

end

end Erdos287.PairPrimeMoment
