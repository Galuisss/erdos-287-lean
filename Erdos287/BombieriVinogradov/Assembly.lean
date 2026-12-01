import Erdos287.BombieriVinogradov.Pointwise

/-! Actual progression discrepancies, with their prime number theorem center. -/

namespace Erdos287.BombieriVinogradov

open scoped Classical
open _root_.BombieriVinogradov.WeightedBombieriVinogradov
open _root_.BombieriVinogradov.VaughanMeanValue

/-- Maximum over reduced classes of the actual weighted progression error at `X`. -/
noncomputable def progressionDiscrepancy (X : ℝ) (q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ,
    |psiProgression ⌊X⌋₊ q (a : ZMod q) - X / (q.totient : ℝ)|

/-- The unweighted mean of actual progression errors through `Q`. -/
noncomputable def meanProgressionDiscrepancy (X : ℝ) (Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, progressionDiscrepancy X q

theorem progressionDiscrepancy_le_global_center {X : ℝ} {q : ℕ} [NeZero q] :
    progressionDiscrepancy X q ≤ maximalWeightedDiscrepancy X q +
      |psiGlobal ⌊X⌋₊ - X| / (q.totient : ℝ) := by
  unfold progressionDiscrepancy
  apply ciSup_le
  intro a
  have hcenter :
      |psiProgression ⌊X⌋₊ q (a : ZMod q) - psiGlobal ⌊X⌋₊ / (q.totient : ℝ)| ≤
        maximalWeightedDiscrepancy X q := by
    unfold maximalWeightedDiscrepancy
    apply le_ciSup_of_le (Set.finite_range (fun a : (ZMod q)ˣ =>
      ⨆ y : Fin (⌊X⌋₊ + 1),
        |psiProgression y.val q (a : ZMod q) - psiGlobal y.val / (q.totient : ℝ)|)).bddAbove a
    exact le_ciSup (Set.finite_range (fun y : Fin (⌊X⌋₊ + 1) =>
      |psiProgression y.val q (a : ZMod q) - psiGlobal y.val / (q.totient : ℝ)|)).bddAbove
      (⟨⌊X⌋₊, Nat.lt_succ_self _⟩ : Fin (⌊X⌋₊ + 1))
  calc
    _ = |(psiProgression ⌊X⌋₊ q (a : ZMod q) - psiGlobal ⌊X⌋₊ / (q.totient : ℝ)) +
        (psiGlobal ⌊X⌋₊ - X) / (q.totient : ℝ)| := by congr 1; ring
    _ ≤ |psiProgression ⌊X⌋₊ q (a : ZMod q) - psiGlobal ⌊X⌋₊ / (q.totient : ℝ)| +
        |(psiGlobal ⌊X⌋₊ - X) / (q.totient : ℝ)| := by
      simpa only [Real.norm_eq_abs] using norm_add_le
        (psiProgression ⌊X⌋₊ q (a : ZMod q) - psiGlobal ⌊X⌋₊ / (q.totient : ℝ))
        ((psiGlobal ⌊X⌋₊ - X) / (q.totient : ℝ))
    _ ≤ _ := by
      have htot : |(q.totient : ℝ)| = q.totient := abs_of_nonneg (Nat.cast_nonneg _)
      rw [abs_div, htot]
      exact add_le_add hcenter (le_refl _)

theorem meanProgressionDiscrepancy_le_global_center (X : ℝ) (Q : ℕ) :
    meanProgressionDiscrepancy X Q ≤ averageWeightedDiscrepancy X Q +
      |psiGlobal ⌊X⌋₊ - X| * (1 + Real.log Q) ^ 2 := by
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, (maximalWeightedDiscrepancy X q +
        |psiGlobal ⌊X⌋₊ - X| / (q.totient : ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      let : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
      exact progressionDiscrepancy_le_global_center
    _ = averageWeightedDiscrepancy X Q + |psiGlobal ⌊X⌋₊ - X| *
        (∑ q ∈ Finset.Icc 1 Q, 1 / (q.totient : ℝ)) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, averageWeightedDiscrepancy]
      congr 1
      apply Finset.sum_congr rfl
      intro q _hq
      ring
    _ ≤ _ := by
      gcongr
      exact _root_.BombieriVinogradov.sum_one_div_totient_le_one_add_log_sq Q

theorem conductor_mean_of_character_estimate (hpoint : CharacterPrimeEstimate)
    {X d : ℝ} (hX : Real.exp 256 ≤ X) (hd : 0 < d) (hd' : d ≤ 1 / 1000)
    (Q : ℕ) (hQ : (Q : ℝ) ≤ X ^ (1 / 2 - d)) :
    primitiveConductorMean X Q ≤
      3000000000000 * (1 + Real.log X) ^ 4 * X ^ (1 - d) := by
  have hX2 := exp_256_two_le hX
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  let R := ⌊X ^ d⌋₊
  have hR1 : 1 ≤ R := Nat.le_floor (by simpa using Real.one_le_rpow hX1 hd.le)
  have hRupper : (R : ℝ) ≤ X ^ d := Nat.floor_le (by positivity)
  have hRlower : X ^ d / 2 ≤ R := by
    have hlt := Nat.lt_floor_add_one (X ^ d)
    have hRcast : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    dsimp [R] at *
    linarith
  have hsmall : ∀ (q : ℕ) [NeZero q], q ≤ R → ∀ χ : DirichletCharacter ℂ q,
      χ ≠ 1 → maximalPsiNorm X χ ≤
        2000000000000 * X ^ (31 / 32 : ℝ) * (1 + Real.log X) ^ 2 := by
    intro q _hq hq χ hχ
    apply maximalPsiNorm_small_conductor hpoint hX _ χ hχ
    exact ((Nat.cast_le.mpr hq).trans hRupper).trans
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : d ≤ 1 / 2))
  by_cases hRQ : R ≤ Q
  · exact conductor_mean_numerical hX2 hd hd' R Q hR1 hRQ hRlower hRupper hQ hsmall
  · have hQR : Q ≤ R := le_of_lt (lt_of_not_ge hRQ)
    have hm := small_conductor_mean_le X Q
      (by positivity : 0 ≤ 2000000000000 * X ^ (31 / 32 : ℝ) * (1 + Real.log X) ^ 2)
      (fun q hq hqQ χ hχ => hsmall q (hqQ.trans hQR) χ hχ)
    have hlX := Real.log_nonneg hX1
    have hL : 1 ≤ 1 + Real.log X := by linarith
    have hL24 : (1 + Real.log X) ^ 2 ≤ (1 + Real.log X) ^ 4 :=
      pow_le_pow_right₀ hL (by norm_num)
    have hQRpow : (Q : ℝ) ≤ X ^ d := (Nat.cast_le.mpr hQR).trans hRupper
    calc
      _ ≤ Q * (2000000000000 * X ^ (31 / 32 : ℝ) * (1 + Real.log X) ^ 2) := hm
      _ ≤ X ^ d * (2000000000000 * X ^ (31 / 32 : ℝ) * (1 + Real.log X) ^ 2) := by gcongr
      _ = 2000000000000 * (1 + Real.log X) ^ 2 * (X ^ d * X ^ (31 / 32 : ℝ)) := by ring
      _ ≤ 2000000000000 * (1 + Real.log X) ^ 4 * X ^ (1 - d) := by
        gcongr
        exact small_conductor_power hX1 hd'
      _ ≤ _ := by
        have : 0 ≤ (1 + Real.log X) ^ 4 * X ^ (1 - d) := by positivity
        nlinarith

theorem sub_square_root_mean_of_character_estimate (hpoint : CharacterPrimeEstimate)
    {X d : ℝ} (hX : Real.exp 256 ≤ X) (hd : 0 < d) (hd' : d ≤ 1 / 1000)
    (Q : ℕ) (hQ : (Q : ℝ) ≤ X ^ (1 / 2 - d)) :
    meanProgressionDiscrepancy X Q ≤
      10000000000000 * (1 + Real.log X) ^ 8 * X ^ (1 - d) := by
  have hX2 := exp_256_two_le hX
  by_cases hQzero : Q = 0
  · subst Q
    simp only [meanProgressionDiscrepancy, Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1),
      Finset.sum_empty]
    positivity
  have hQ1 : 1 ≤ Q := by omega
  have hX1 : 1 ≤ X := by linarith
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have hQX : (Q : ℝ) ≤ X := hQ.trans <|
    (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 1 / 2 - d ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hlX := Real.log_nonneg hX1
  have hlQ := Real.log_nonneg (show (1 : ℝ) ≤ Q by exact_mod_cast hQ1)
  have hlQX := Real.log_le_log hQpos hQX
  have hL : 1 ≤ 1 + Real.log X := by linarith
  have hL48 : (1 + Real.log X) ^ 4 ≤ (1 + Real.log X) ^ 8 :=
    pow_le_pow_right₀ hL (by norm_num)
  have hglobal := psiGlobal_error hpoint
    ((Real.exp_le_exp.mpr (by norm_num : (128 : ℝ) ≤ 256)).trans hX)
  have hpower : X ^ (31 / 32 : ℝ) ≤ X ^ (1 - d) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hcenter : |psiGlobal ⌊X⌋₊ - X| * (1 + Real.log Q) ^ 2 ≤
      1000000000000 * (1 + Real.log X) ^ 8 * X ^ (1 - d) := by
    calc
      _ ≤ (1000000000000 * X ^ (31 / 32 : ℝ) * (1 + Real.log X) ^ 2) *
          (1 + Real.log X) ^ 2 := by
        apply mul_le_mul
        · exact hglobal
        · gcongr
        · positivity
        · positivity
      _ = 1000000000000 * (1 + Real.log X) ^ 4 * X ^ (31 / 32 : ℝ) := by ring
      _ ≤ _ := by gcongr
  have hmean := discrepancy_numerical hX2 hd Q hQ1 hQ
    (conductor_mean_of_character_estimate hpoint hX hd hd' Q hQ)
  have hred := meanProgressionDiscrepancy_le_global_center X Q
  have : 0 ≤ (1 + Real.log X) ^ 8 * X ^ (1 - d) := by positivity
  nlinarith

end Erdos287.BombieriVinogradov
