import Erdos287.RootDistributionReduction.PrefixZeroMode.FixedShortAverage
import Erdos287.RootDistributionReduction.PrefixZeroMode.HBRawShortBounds

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage
open _root_.BombieriVinogradov.VaughanMeanValue
open scoped Classical

private theorem masked_window_divisor_envelope (α : ℕ → ℂ) (M D r : ℕ)
    (v w L R u : ℝ)
    (hα : ∀ n ∈ Icc 1 M, ‖α n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8) :
    ∀ n ∈ Icc 1 M,
      ‖(typeILongCutoff r w L R (u * n) : ℂ) * (if n.Coprime D then α n else 0)‖ ≤
        (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8 := by
  intro n hn
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (typeILongCutoff_bounds r w L R _).1]
  have hm : ‖(if n.Coprime D then α n else 0)‖ ≤ ‖α n‖ := by split_ifs <;> simp
  exact (mul_le_mul (typeILongCutoff_bounds r w L R _).2 hm (norm_nonneg _) zero_le_one).trans
    (by simpa only [one_mul] using hα n hn)

/-- The original raw HB columns, fixed masks and both product windows satisfy weighted B2. -/
theorem hbBoxRight_raw_weighted_ratioMean_sq_bound {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) (α : ℕ → ℂ) {v V : ℝ}
    (hv : 1000000000000000000000000 ≤ v)
    (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val)
    (H J : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (hα : ∀ n ∈ Icc 1 ⌊2 * V⌋₊, ‖α n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (A B r : ℕ) (hB : 1 ≤ B) {w₁ w₂ u : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hu : 0 ≤ u)
    (L₁ R₁ L₂ R₂ : ℝ) :
    divisorWeightedRatioMean
      (fun n => (typeILongCutoff r w₁ L₁ R₁ (u * n) : ℂ) *
        (if n.Coprime A then α n else 0))
      (fun n => (typeILongCutoff r w₂ L₂ R₂ (u * n) : ℂ) *
        (if n.Coprime B then hbRawShortColumn U j a box selection n else 0)) ⌊2 * V⌋₊ H J ^ 2 ≤
      108 * (B.divisors.card : ℝ) ^ 2 * V ^ 4 * (2 + v) ^ 65552 *
        (1 + Real.log H) ^ (2 ^ (2 * J + 1)) * Real.exp (-Real.sqrt v / 2) := by
  have hv0 : 0 ≤ v := by linarith
  have hV1 : 1 ≤ V := (Real.one_le_exp (by linarith : 0 ≤ v / 15)).trans hVlower
  have hV0 : 0 ≤ V := zero_le_one.trans hV1
  have hlogH : 0 ≤ Real.log H := by
    by_cases h : H = 0
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  have hHM : H ≤ ⌊2 * V⌋₊ := Nat.le_floor <|
    hH.trans ((mul_le_of_le_one_right hV0
      (Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg v]))).trans
      (by linarith : V ≤ 2 * V))
  have hlogM : Real.log (⌊2 * V⌋₊ : ℝ) ≤ v := by
    by_cases h : ⌊2 * V⌋₊ = 0
    · simpa [h] using hv0
    · have hp : (0 : ℝ) < ⌊2 * V⌋₊ := by exact_mod_cast Nat.pos_of_ne_zero h
      have hx : (⌊2 * V⌋₊ : ℝ) ≤ Real.exp v :=
        (Nat.floor_le (by positivity)).trans
          ((by linarith : 2 * V ≤ 4 * V).trans
            (four_mul_support_le_exp (by linarith) hVupper))
      simpa only [Real.log_exp] using Real.log_le_log hp hx
  have hαA : ∀ n ∈ Icc 1 ⌊2 * V⌋₊,
      ‖(if n.Coprime A then α n else 0)‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8 := by
    intro n hn
    split_ifs
    · exact hα n hn
    · simp only [norm_zero]; positivity
  have hβ : ∀ n ∈ Icc 1 ⌊2 * V⌋₊,
      ‖hbRawShortColumn U j a box selection n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8 := by
    intro n hn
    exact hbRawShortColumn_divisor_envelope hk U j a box selection e hmax
      (by linarith) hVupper hprod n (mem_Icc.mp hn).1
  have hm := coefficientMass_product_bound _ _ ⌊2 * V⌋₊ hv0 hlogM
    (masked_window_divisor_envelope α _ A r v w₁ L₁ R₁ u hα)
    (masked_window_divisor_envelope _ _ B r v w₂ L₂ R₂ u hβ)
  have hb := hbBoxRight_raw_smooth_coprime_ratioMean_bound hk U j a box selection e hmax
    (fun n => if n.Coprime A then α n else 0) hv hVlower hVupper hprod hbox H hH hαA
    B r hB hw₁ hw₂ hu L₁ R₁ L₂ R₂
  have hs := divisorWeightedRatioMean_sq_le
    (fun n => (typeILongCutoff r w₁ L₁ R₁ (u * n) : ℂ) *
      (if n.Coprime A then α n else 0))
    (fun n => (typeILongCutoff r w₂ L₂ R₂ (u * n) : ℂ) *
      (if n.Coprime B then hbRawShortColumn U j a box selection n else 0))
    ⌊2 * V⌋₊ H J hHM
  apply hs.trans
  have hM : (⌊2 * V⌋₊ : ℝ) ≤ 2 * V := Nat.floor_le (by positivity)
  calc
    _ ≤ (3 * ⌊2 * V⌋₊ * ((⌊2 * V⌋₊ : ℝ) * (2 + v) ^ 65552)) *
        (1 + Real.log H) ^ (2 ^ (2 * J + 1)) *
          (9 * (B.divisors.card : ℝ) ^ 2 * (V ^ 2 * Real.exp (-Real.sqrt v / 2))) := by
      apply mul_le_mul
      · gcongr
      · exact hb
      · unfold ratioMean
        apply sum_nonneg
        intro q hq
        letI : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
        exact maximalRatioError_nonneg _ _ _ _
      · positivity
    _ ≤ (3 * (2 * V) * ((2 * V) * (2 + v) ^ 65552)) *
        (1 + Real.log H) ^ (2 ^ (2 * J + 1)) *
          (9 * (B.divisors.card : ℝ) ^ 2 * (V ^ 2 * Real.exp (-Real.sqrt v / 2))) := by gcongr
    _ = _ := by
      generalize (2 + v) ^ (65552 : ℕ) = X
      generalize (1 + Real.log H) ^ (2 ^ (2 * J + 1)) = Y
      ring

end
end Erdos287.PairPrimeMoment
