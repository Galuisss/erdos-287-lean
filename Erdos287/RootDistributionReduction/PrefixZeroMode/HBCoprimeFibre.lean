import Erdos287.RootDistributionReduction.PrefixZeroMode.MaskFibreMean
import Erdos287.RootDistributionReduction.PrefixZeroMode.HBFibreMean
import Erdos287.RootDistributionReduction.PrefixZeroMode.PhysicalRatio
import Erdos287.RootDistributionReduction.PrefixZeroMode.RootRatioClass

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Erdos287.RatioAverage
open scoped Classical

def hbRoughShortColumn (U j a : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (v : ℝ) (n : ℕ) : ℂ :=
  (roughArithmetic (Real.exp (v ^ (1 / 4 : ℝ)))
    (dyadicArithmeticFactor (hbBoxRight U j box selection) a) n : ℂ)

section

variable {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
  (box : Fin (HeathBrown.factors U j).length → ℕ)
  (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
  (hmax : ∀ i, box (e i).val ≤ box (e 0).val) (α : ℕ → ℂ) {v V : ℝ}
  (hv : 1000000000000000000000000 ≤ v)
  (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
  (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
  (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val)
  (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
  (hα : ∀ n ∈ Icc 1 ⌊2 * V⌋₊, ‖α n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
  (A B R J r : ℕ) (hA : 0 < A) (hB : 0 < B)
  {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (L₁ R₁ L₂ R₂ : ℝ)

include hk e hmax hv hVlower hVupper hprod hbox hH hα hA hB hw₁ hw₂

theorem hbBoxRight_coprime_small_gcd_fibre_bound {u : ℝ} (hu : 0 ≤ u) :
    (∑ t ∈ (Icc 1 R).filter (fun t ↦ Nat.gcd (A * t) B ≤ H),
      (t.divisors.card : ℝ) ^ J / (Nat.lcm (A * t) B : ℝ) *
        maximalRatioError
          (coprimeCoefficient (A * t) (smoothProductWindowCoefficient r w₁ L₁ R₁ u α))
          (coprimeCoefficient B (smoothProductWindowCoefficient r w₂ L₂ R₂ u (hbRoughShortColumn U j a box selection v)))
          ⌊2 * V⌋₊ (Nat.gcd (A * t) B)) ≤
      9 * ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ (2 * J + 3) *
        (1 + Real.log R) ^ (2 ^ (J + 1)) * (V ^ 2 * Real.exp (-Real.sqrt v / 2)) := by
  have hright : coprimeCoefficient B
      (smoothProductWindowCoefficient r w₂ L₂ R₂ u (hbRoughShortColumn U j a box selection v)) =
      fun n : ℕ ↦ (typeILongCutoff r w₂ L₂ R₂ (u * n) : ℂ) *
        (if n.Coprime B then hbRoughShortColumn U j a box selection v n else 0) := by
    funext n
    unfold coprimeCoefficient smoothProductWindowCoefficient
    split_ifs <;> simp
  have hmean (d : ℕ) (hd : d ∈ Icc 1 R) :
      ratioMean (divisorMaskedCoefficient A d (smoothProductWindowCoefficient r w₁ L₁ R₁ u α))
        (coprimeCoefficient B (smoothProductWindowCoefficient r w₂ L₂ R₂ u (hbRoughShortColumn U j a box selection v)))
        ⌊2 * V⌋₊ H ≤ 9 * (B.divisors.card : ℝ) ^ 2 * (V ^ 2 * Real.exp (-Real.sqrt v / 2)) := by
    have hleft : divisorMaskedCoefficient A d (smoothProductWindowCoefficient r w₁ L₁ R₁ u α) =
        fun n : ℕ ↦ (typeILongCutoff r w₁ L₁ R₁ (u * n) : ℂ) * divisorMaskedCoefficient A d α n := by
      funext n
      unfold divisorMaskedCoefficient smoothProductWindowCoefficient
      split_ifs <;> simp
    rw [hleft, hright]
    exact hbBoxRight_smooth_coprime_ratioMean_bound hk U j a box selection e hmax
      (divisorMaskedCoefficient A d α) hv hVlower hVupper hprod hbox H hH
      (fun n hn ↦ (divisorMaskedCoefficient_norm_le A d α n).trans (hα n hn)) B r hB
      hw₁ hw₂ hu L₁ R₁ L₂ R₂
  have hh := coprime_mask_small_fibre_mean_le A B R J ⌊2 * V⌋₊ H hA hB
    (smoothProductWindowCoefficient r w₁ L₁ R₁ u α)
    (coprimeCoefficient B (smoothProductWindowCoefficient r w₂ L₂ R₂ u (hbRoughShortColumn U j a box selection v)))
    (by positivity) hmean
  change (∑ t ∈ (Icc 1 R).filter (fun t ↦ Nat.gcd (A * t) B ≤ H),
    (t.divisors.card : ℝ) ^ J / (Nat.lcm (A * t) B : ℝ) *
      maximalRatioError (fun n : ℕ ↦ if n.Coprime (A * t) then
        smoothProductWindowCoefficient r w₁ L₁ R₁ u α n else 0) _ _ _) ≤ _
  apply hh.trans
  apply le_of_eq
  rw [show 2 * J + 3 = (2 * J + 1) + 2 by omega, pow_add]
  ring

theorem hbBoxRight_coprime_small_gcd_fibre_phi_bound (rPhi : ℕ) {longScale : ℝ} (hscale : 0 ≤ longScale)
    (ρ : ∀ t : ℕ, (ZMod (Nat.gcd (A * t) B))ˣ) :
    (∑ t ∈ (Icc 1 R).filter (fun t ↦ Nat.gcd (A * t) B ≤ H),
      (t.divisors.card : ℝ) ^ J / (Nat.lcm (A * t) B : ℝ) *
        ‖∫ x : ℝ, (DICutoff.phi rPhi x : ℂ) * ratioError (Icc 1 ⌊2 * V⌋₊) (Icc 1 ⌊2 * V⌋₊)
          (coprimeCoefficient (A * t) (smoothProductWindowCoefficient r w₁ L₁ R₁ (longScale * x) α))
          (coprimeCoefficient B (smoothProductWindowCoefficient r w₂ L₂ R₂ (longScale * x)
            (hbRoughShortColumn U j a box selection v))) (Nat.gcd (A * t) B) (ρ t)‖) ≤
      45 * ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ (2 * J + 3) *
        (1 + Real.log R) ^ (2 ^ (J + 1)) * (V ^ 2 * Real.exp (-Real.sqrt v / 2)) := by
  let S := (Icc 1 R).filter (fun t ↦ Nat.gcd (A * t) B ≤ H)
  let w : ℕ → ℝ := fun t ↦ (t.divisors.card : ℝ) ^ J / (Nat.lcm (A * t) B : ℝ)
  let F : ℕ → ℝ → ℂ := fun t x ↦ ratioError (Icc 1 ⌊2 * V⌋₊) (Icc 1 ⌊2 * V⌋₊)
    (coprimeCoefficient (A * t) (smoothProductWindowCoefficient r w₁ L₁ R₁ (longScale * x) α))
    (coprimeCoefficient B (smoothProductWindowCoefficient r w₂ L₂ R₂ (longScale * x)
      (hbRoughShortColumn U j a box selection v))) (Nat.gcd (A * t) B) (ρ t)
  have hcont (t : ℕ) : Continuous (F t) := by
    apply continuous_ratioError_coefficients
    · intro n
      unfold coprimeCoefficient smoothProductWindowCoefficient
      split_ifs
      · exact ((Complex.continuous_ofReal.comp ((typeILongCutoff_contDiff r w₁ L₁ R₁).continuous.comp
          ((continuous_const.mul continuous_id).mul continuous_const)))).mul continuous_const
      · exact continuous_const
    · intro n
      unfold coprimeCoefficient smoothProductWindowCoefficient
      split_ifs
      · exact ((Complex.continuous_ofReal.comp ((typeILongCutoff_contDiff r w₂ L₂ R₂).continuous.comp
          ((continuous_const.mul continuous_id).mul continuous_const)))).mul continuous_const
      · exact continuous_const
  have hpoint (x : ℝ) (hx : 0 ≤ x) : (∑ t ∈ S, w t * ‖F t x‖) ≤
      9 * ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ (2 * J + 3) *
        (1 + Real.log R) ^ (2 ^ (J + 1)) * (V ^ 2 * Real.exp (-Real.sqrt v / 2)) := by
    apply le_trans _ (hbBoxRight_coprime_small_gcd_fibre_bound hk U j a box selection e hmax α
      hv hVlower hVupper hprod hbox H hH hα A B R J r hA hB hw₁ hw₂ L₁ R₁ L₂ R₂
        (mul_nonneg hscale hx))
    apply sum_le_sum
    intro t ht
    letI : NeZero (Nat.gcd (A * t) B) := ⟨(Nat.gcd_pos_of_pos_right _ hB).ne'⟩
    exact mul_le_mul_of_nonneg_left (norm_ratioError_le_maximal _ _ _ _ (ρ t)) (by dsimp only [w]; positivity)
  have hh := phi_integral_weighted_sum_norm_le S w (fun t ht ↦ by dsimp only [w]; positivity)
    F (fun t ht ↦ hcont t) rPhi (by positivity) hpoint
  convert hh using 1 <;> ring

end

end

end Erdos287.PairPrimeMoment
