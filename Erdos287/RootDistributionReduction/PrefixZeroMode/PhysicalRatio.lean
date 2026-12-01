import Erdos287.RootDistributionReduction.PrefixZeroMode.PhiIntegral

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Erdos287.RatioAverage
open scoped Classical

def smoothProductWindowCoefficient (r : ℕ) (w L R u : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  (typeILongCutoff r w L R (u * n) : ℂ) * a n

def productWindowRatioPhiIntegral (rPhi r M H : ℕ) (longScale w₁ L₁ R₁ w₂ L₂ R₂ : ℝ)
    (a b : ℕ → ℂ) (ρ : (q : ℕ) → (ZMod q)ˣ) : ℝ :=
  ∑ q ∈ Icc 1 H, ‖∫ x : ℝ, (DICutoff.phi rPhi x : ℂ) *
    ratioError (Icc 1 M) (Icc 1 M)
      (smoothProductWindowCoefficient r w₁ L₁ R₁ (longScale * x) a)
      (smoothProductWindowCoefficient r w₂ L₂ R₂ (longScale * x) b) q (ρ q)‖

theorem productWindowRatioPhiIntegral_bound {k : ℕ} (B : RoughBox k) (hk : k ≤ 7)
    (a : ℕ → ℂ) {v V T : ℝ} (hv : 1000000000000000000000000 ≤ v)
    (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (hT : 1 ≤ T) (t : Fin k → ℝ) (ht : ∀ i, 1 ≤ t i) (hmax : ∀ i, t i ≤ T)
    (hL0 : T ≤ (B.frontLower : ℝ)) (hU0 : (B.frontUpper : ℝ) ≤ 2 * T)
    (hL : ∀ i, t i ≤ B.tailLower i) (hU : ∀ i, (B.tailUpper i : ℝ) ≤ 2 * t i)
    (hprod : T * ∏ i, t i ≤ 2 * V) (hbox : V ≤ (2 : ℝ) ^ (k + 1) * T * ∏ i, t i)
    (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (ha : ∀ n ∈ Icc 1 ⌊2 * V⌋₊, ‖a n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (A Z D rPhi r : ℕ) (hD : 1 ≤ D) {w₁ w₂ longScale : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hScale : 0 ≤ longScale)
    (L₁ R₁ L₂ R₂ : ℝ) (ρ : (q : ℕ) → (ZMod q)ˣ) :
    productWindowRatioPhiIntegral rPhi r ⌊2 * V⌋₊ H longScale w₁ L₁ R₁ w₂ L₂ R₂ a
      (fun n ↦ if n.Coprime D then B.coefficient (Real.exp (v ^ (1 / 4 : ℝ))) A Z n else 0) ρ ≤
        45 * (D.divisors.card : ℝ) ^ 2 * (V ^ 2 * Real.exp (-Real.sqrt v / 2)) := by
  let b : ℕ → ℂ := fun n ↦ if n.Coprime D then
    B.coefficient (Real.exp (v ^ (1 / 4 : ℝ))) A Z n else 0
  let F : ℕ → ℝ → ℂ := fun q x ↦ ratioError (Icc 1 ⌊2 * V⌋₊) (Icc 1 ⌊2 * V⌋₊)
    (smoothProductWindowCoefficient r w₁ L₁ R₁ (longScale * x) a)
    (smoothProductWindowCoefficient r w₂ L₂ R₂ (longScale * x) b) q (ρ q)
  have hcont (q : ℕ) : Continuous (F q) := by
    apply continuous_ratioError_coefficients
    · intro n
      exact (Complex.continuous_ofReal.comp ((typeILongCutoff_contDiff r w₁ L₁ R₁).continuous.comp
        ((continuous_const.mul continuous_id).mul continuous_const))).mul continuous_const
    · intro n
      exact (Complex.continuous_ofReal.comp ((typeILongCutoff_contDiff r w₂ L₂ R₂).continuous.comp
        ((continuous_const.mul continuous_id).mul continuous_const))).mul continuous_const
  have hpoint (x : ℝ) (hx : 0 ≤ x) : (∑ q ∈ Icc 1 H, ‖F q x‖) ≤
      9 * (D.divisors.card : ℝ) ^ 2 * (V ^ 2 * Real.exp (-Real.sqrt v / 2)) := by
    calc
      _ ≤ ratioMean (smoothProductWindowCoefficient r w₁ L₁ R₁ (longScale * x) a)
          (smoothProductWindowCoefficient r w₂ L₂ R₂ (longScale * x) b) ⌊2 * V⌋₊ H := by
        apply sum_le_sum
        intro q hq
        letI : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
        exact norm_ratioError_le_maximal _ _ _ q (ρ q)
      _ ≤ _ := smooth_coprime_product_ratioMean_bound B hk a hv hVlower hVupper hT t ht hmax
        hL0 hU0 hL hU hprod hbox H hH ha A Z D r hD hw₁ hw₂ (mul_nonneg hScale hx) L₁ R₁ L₂ R₂
  have hi := phi_integral_sum_norm_le (Icc 1 H) F (fun q hq ↦ hcont q) rPhi
    (show 0 ≤ 9 * (D.divisors.card : ℝ) ^ 2 * (V ^ 2 * Real.exp (-Real.sqrt v / 2)) by positivity) hpoint
  calc
    _ ≤ 5 * (9 * (D.divisors.card : ℝ) ^ 2 * (V ^ 2 * Real.exp (-Real.sqrt v / 2))) := hi
    _ = _ := by ring

end

end Erdos287.PairPrimeMoment
