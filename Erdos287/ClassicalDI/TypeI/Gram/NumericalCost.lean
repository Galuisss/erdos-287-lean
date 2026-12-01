import Erdos287.ClassicalDI.TypeI.Gram.NativeBox
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.RoundedBudget

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section
open Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Threshold.spectralConstant

def nativeNumericalCost (x : ℝ) : ℝ :=
  Threshold.spectralConstant ^ (2 : ℕ) * x ^ (30 * IntervalMean.d + 20 * DITail.omega)

theorem native_numerical_constants {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    {Jv Jw : ℕ} (hv : ((Jv + 1 : ℕ) : ℝ) ≤ x ^ DITail.omega)
    (hw : ((Jw + 1 : ℕ) : ℝ) ≤ x ^ DITail.omega) :
    100 * x ^ (3 * DITail.omega) ≤ nativeNumericalCost x ∧
      2 * ((Jv + 1 : ℕ) : ℝ) * ((Jw + 1 : ℕ) : ℝ) *
        Real.sqrt (8 * Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 16 * DITail.omega)) ≤
        nativeNumericalCost x := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hC : (100 : ℝ) ≤ Threshold.spectralConstant :=
    (by linarith [Real.add_one_le_exp (1000000 : ℝ)] : (100 : ℝ) ≤ Real.exp 1000000).trans
      Threshold.exp_oneMillion_le_spectralConstant
  have hC1 : 1 ≤ Threshold.spectralConstant := by linarith
  have hC2 : 100 ≤ Threshold.spectralConstant ^ (2 : ℕ) := by nlinarith
  have hE : 1 ≤ x ^ (30 * IntervalMean.d + 16 * DITail.omega) :=
    Real.one_le_rpow hx1 (by norm_num [IntervalMean.d, DITail.omega])
  have hZ : 8 ≤ Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 16 * DITail.omega) :=
    (by linarith : (8 : ℝ) ≤ Threshold.spectralConstant).trans
      (le_mul_of_one_le_right Threshold.spectralConstant_pos.le hE)
  have hs : Real.sqrt (8 * Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 16 * DITail.omega)) ≤
      Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 16 * DITail.omega) := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith only [mul_nonneg (by linarith : 0 ≤ Threshold.spectralConstant *
        x ^ (30 * IntervalMean.d + 16 * DITail.omega)) (by linarith : 0 ≤
        Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 16 * DITail.omega) - 8)]
  constructor
  · exact mul_le_mul hC2 (Real.rpow_le_rpow_of_exponent_le hx1
      (by norm_num [IntervalMean.d, DITail.omega])) (by positivity) (by positivity)
  · calc
      _ ≤ 2 * x ^ DITail.omega * x ^ DITail.omega *
          (Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 16 * DITail.omega)) := by
        gcongr
      _ = (2 * Threshold.spectralConstant) * x ^ (30 * IntervalMean.d + 18 * DITail.omega) := by
        rw [show 2 * x ^ DITail.omega * x ^ DITail.omega *
            (Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 16 * DITail.omega)) =
            (2 * Threshold.spectralConstant) * (x ^ DITail.omega * x ^ DITail.omega *
              x ^ (30 * IntervalMean.d + 16 * DITail.omega)) by ring,
          ← Real.rpow_add hx0, ← Real.rpow_add hx0]
        congr 2
        ring
      _ ≤ _ := mul_le_mul (by nlinarith : 2 * Threshold.spectralConstant ≤ Threshold.spectralConstant ^ (2 : ℕ))
        (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [DITail.omega])) (by positivity) (by positivity)

theorem nativeGramCost_two_terms {x θ ξ ρ m : ℝ} (g : FixedScales x θ ξ ρ m)
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hC : 0 ≤ g.C) (hD : 0 ≤ g.D)
    (hK : 0 ≤ nativeKCap g) (R₀ H₀ Jv Jw : ℕ)
    (hv : ((Jv + 1 : ℕ) : ℝ) ≤ x ^ DITail.omega)
    (hw : ((Jw + 1 : ℕ) : ℝ) ≤ x ^ DITail.omega) :
    nativeGramCost g R₀ H₀ Jv Jw ≤ nativeNumericalCost x *
      (g.C * g.D * R₀ * H₀ + (R₀ : ℝ) * H₀ * Real.sqrt (nativeKCap g)) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hc := native_numerical_constants hx hv hw
  have hCsp := Threshold.spectralConstant_pos
  have he : Real.sqrt (nativeOffDiagonalSquare g R₀ H₀) =
      Real.sqrt (8 * Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 16 * DITail.omega)) *
        Real.sqrt (nativeKCap g) * ((R₀ : ℝ) * H₀) := by
    unfold nativeOffDiagonalSquare
    rw [show 8 * Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 16 * DITail.omega) *
        nativeKCap g * (R₀ : ℝ) ^ 2 * H₀ ^ 2 =
        (8 * Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 16 * DITail.omega)) *
          nativeKCap g * ((R₀ : ℝ) * H₀) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  unfold nativeGramCost
  rw [he]
  have hd := mul_le_mul_of_nonneg_right hc.1 (show 0 ≤ g.C * g.D * R₀ * H₀ by positivity)
  have ho := mul_le_mul_of_nonneg_right hc.2 (show 0 ≤ (R₀ : ℝ) * H₀ * Real.sqrt (nativeKCap g) by positivity)
  convert add_le_add hd ho using 1 <;> push_cast <;> ring

theorem native_indices_budget {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (d R₀ H₀ : ℕ) (A : ℤ)
    (hv0 : 1 ≤ 4 * ((d : ℝ) * R₀) ^ 2) (hv : 4 * ((d : ℝ) * R₀) ^ 2 ≤ x ^ (10 : ℕ))
    (hw0 : 1 ≤ 4 * (A.natAbs : ℝ) * R₀ * H₀)
    (hw : 4 * (A.natAbs : ℝ) * R₀ * H₀ ≤ x ^ (10 : ℕ)) :
    ((nativeModulusIndex d R₀ + 1 : ℕ) : ℝ) ≤ x ^ DITail.omega ∧
      ((nativeDeterminantIndex A R₀ H₀ + 1 : ℕ) : ℝ) ≤ x ^ DITail.omega :=
  ⟨secondHRoundIndex_budget_M26 (Threshold.legacy_quarter_le hx) hv0 hv,
    secondHRoundIndex_budget_M26 (Threshold.legacy_quarter_le hx) hw0 hw⟩

end
end Erdos287.ClassicalDI.TypeI.Gram
