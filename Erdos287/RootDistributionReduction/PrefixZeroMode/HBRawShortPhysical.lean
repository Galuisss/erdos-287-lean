import Erdos287.RootDistributionReduction.PrefixZeroMode.HBRawWeighted
import Erdos287.RootDistributionReduction.PrefixZeroMode.SqrtBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Erdos287.RatioAverage
open scoped Classical

/-- The physical small-gcd term retains the common dyadic short scale after integration. -/
theorem hbBoxRight_raw_common_short_phi_bound {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) (α : ℕ → ℂ) {v V : ℝ}
    (hv : 1000000000000000000000000 ≤ v)
    (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val)
    (H J : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (hα : ∀ n ∈ Icc 1 ⌊2 * V⌋₊, ‖α n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (A B g L S r rPhi : ℕ) (hB : 1 ≤ B) (hg : 0 < g) (hL : 0 < L) (hS : 0 < S)
    (T : Finset ℕ) (hTS : ∀ s ∈ T, S ≤ s) (hTH : ∀ s ∈ T, g * s ≤ H)
    {w₁ w₂ longScale : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hscale : 0 ≤ longScale)
    (L₁ R₁ L₂ R₂ : ℝ) (ρ : ∀ s : ℕ, (ZMod (g * s))ˣ) :
    (∑ s ∈ T, (s.divisors.card : ℝ) ^ J / ((s : ℝ) * L) *
      ‖∫ x : ℝ, (DICutoff.phi rPhi x : ℂ) * ratioError (Icc 1 ⌊2 * V⌋₊) (Icc 1 ⌊2 * V⌋₊)
        (fun n => if n.Coprime (A * s) then
          (typeILongCutoff r w₁ L₁ R₁ ((longScale * x) * n) : ℂ) * α n else 0)
        (fun n => if n.Coprime (B * s) then
          (typeILongCutoff r w₂ L₂ R₂ ((longScale * x) * n) : ℂ) *
            hbRawShortColumn U j a box selection n else 0) (g * s) (ρ s)‖) ≤
      (5 / ((S : ℝ) * L)) * Real.sqrt
        (108 * (B.divisors.card : ℝ) ^ 2 * V ^ 4 * (2 + v) ^ 65552 *
          (1 + Real.log H) ^ (2 ^ (2 * J + 1)) * Real.exp (-Real.sqrt v / 2)) := by
  let w : ℕ → ℝ := fun s => (s.divisors.card : ℝ) ^ J / ((s : ℝ) * L)
  let F : ℕ → ℝ → ℂ := fun s x => ratioError (Icc 1 ⌊2 * V⌋₊) (Icc 1 ⌊2 * V⌋₊)
    (fun n => if n.Coprime (A * s) then
      (typeILongCutoff r w₁ L₁ R₁ ((longScale * x) * n) : ℂ) * α n else 0)
    (fun n => if n.Coprime (B * s) then
      (typeILongCutoff r w₂ L₂ R₂ ((longScale * x) * n) : ℂ) *
        hbRawShortColumn U j a box selection n else 0) (g * s) (ρ s)
  let K := Real.sqrt
    (108 * (B.divisors.card : ℝ) ^ 2 * V ^ 4 * (2 + v) ^ 65552 *
      (1 + Real.log H) ^ (2 ^ (2 * J + 1)) * Real.exp (-Real.sqrt v / 2))
  have hcont (s : ℕ) : Continuous (F s) := by
    dsimp only [F]
    apply continuous_ratioError_coefficients
    · intro n
      by_cases hn : n.Coprime (A * s)
      · simp only [ite_eq_left hn]
        exact (Complex.continuous_ofReal.comp
          ((typeILongCutoff_contDiff r w₁ L₁ R₁).continuous.comp
            ((continuous_const.mul continuous_id).mul continuous_const))).mul continuous_const
      · simp only [hn, ite_false]
        exact continuous_const
    · intro n
      by_cases hn : n.Coprime (B * s)
      · simp only [ite_eq_left hn]
        exact (Complex.continuous_ofReal.comp
          ((typeILongCutoff_contDiff r w₂ L₂ R₂).continuous.comp
            ((continuous_const.mul continuous_id).mul continuous_const))).mul continuous_const
      · simp only [hn, ite_false]
        exact continuous_const
  have hpoint (x : ℝ) (hx : 0 ≤ x) : (∑ s ∈ T, w s * ‖F s x‖) ≤
      (1 / ((S : ℝ) * L)) * K := by
    calc
      _ ≤ ∑ s ∈ T, w s * maximalRatioError
          (fun n => if n.Coprime (A * s) then
            (typeILongCutoff r w₁ L₁ R₁ ((longScale * x) * n) : ℂ) * α n else 0)
          (fun n => if n.Coprime (B * s) then
            (typeILongCutoff r w₂ L₂ R₂ ((longScale * x) * n) : ℂ) *
              hbRawShortColumn U j a box selection n else 0) ⌊2 * V⌋₊ (g * s) := by
        apply sum_le_sum
        intro s hs
        letI : NeZero (g * s) := ⟨(Nat.mul_pos hg (hS.trans_le (hTS s hs))).ne'⟩
        exact mul_le_mul_of_nonneg_left (norm_ratioError_le_maximal _ _ _ _ (ρ s)) (by
          dsimp only [w]; positivity)
      _ ≤ (1 / ((S : ℝ) * L)) * divisorWeightedRatioMean
          (fun n => if n.Coprime A then
            (typeILongCutoff r w₁ L₁ R₁ ((longScale * x) * n) : ℂ) * α n else 0)
          (fun n => if n.Coprime B then
            (typeILongCutoff r w₂ L₂ R₂ ((longScale * x) * n) : ℂ) *
              hbRawShortColumn U j a box selection n else 0) ⌊2 * V⌋₊ H J :=
        common_short_ratio_mean_le _ _ _ A B g L S H J hg hL hS T hTS hTH
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.le_sqrt_of_sq_le
        simpa only [mul_ite, mul_zero] using
          hbBoxRight_raw_weighted_ratioMean_sq_bound hk U j a box selection e hmax α
            hv hVlower hVupper hprod hbox H J hH hα A B r hB hw₁ hw₂
            (mul_nonneg hscale hx) L₁ R₁ L₂ R₂
  have hi := phi_integral_weighted_sum_norm_le T w (fun s hs => by dsimp only [w]; positivity)
    F (fun s hs => hcont s) rPhi (by dsimp only [K]; positivity) hpoint
  convert hi using 1 <;> dsimp only [K] <;> ring

end
end Erdos287.PairPrimeMoment
