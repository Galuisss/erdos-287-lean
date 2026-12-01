import Erdos287.RootDistributionReduction.PrefixZeroMode.RootRatioClass
import Erdos287.RootDistributionReduction.UnitAuxiliarySlice.DensityExpansion

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Erdos287.RatioAverage
open scoped Classical

attribute [local instance] lcmNeZero
attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem unitDoubleDensity_eq_ratioError (M : ℝ) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    unitDoubleDensity M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ =
      (M / (Nat.lcm q₁ q₂ : ℝ) : ℂ) * (∫ x : ℝ, DICutoff.schwartzPhi DICutoff.order x) *
        ratioError V₁ V₂ (coprimeCoefficient q₁ β₁) (coprimeCoefficient q₂ (fun n ↦ star (β₂ n)))
          (Nat.gcd q₁ q₂) (rootRatioClass (Nat.gcd q₁ q₂) c₁ c₂
            (hc₁.of_dvd_right (Nat.gcd_dvd_left q₁ q₂)) (hc₂.of_dvd_right (Nat.gcd_dvd_right q₁ q₂))) := by
  rw [unitDoubleDensity, unitCompletedRootPair_zero_ratioError q₁ q₂ c₁ c₂ hc₁ hc₂]

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualDensityRatioClass (i j : ActualDensityRoot A e N S T short) :
    (ZMod (Nat.gcd (actualDensityModulus i) (actualDensityModulus j)))ˣ :=
  rootRatioClass _ (actualDensityResidue i) (actualDensityResidue j)
    ((actualDensityResidue_coprime i).of_dvd_right (Nat.gcd_dvd_left _ _))
    ((actualDensityResidue_coprime j).of_dvd_right (Nat.gcd_dvd_right _ _))

/-- The original signed lambda/WF/root coefficient of the concrete ratio discrepancy. -/
def actualDensityRatioTerm (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (M : ℝ) (i j : ActualDensityRoot A e N S T short) : ℂ :=
  actualDensityWeight hN f i * star (actualDensityWeight hN f j) *
    (M / (Nat.lcm (actualDensityModulus i) (actualDensityModulus j) : ℝ) : ℂ) *
      (∫ x : ℝ, DICutoff.schwartzPhi DICutoff.order x) *
        ratioError V V (coprimeCoefficient (actualDensityModulus i) β)
          (coprimeCoefficient (actualDensityModulus j) (fun n ↦ star (β n)))
          (Nat.gcd (actualDensityModulus i) (actualDensityModulus j)) (actualDensityRatioClass i j)

theorem actualDensityPairTerm_eq_ratio (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (V : Finset ℕ) (β : ℕ → ℂ) (M : ℝ)
    (i j : ActualDensityRoot A e N S T short) :
    actualDensityPairTerm hN f V β M i j = actualDensityRatioTerm hN f V β M i j := by
  unfold actualDensityPairTerm actualDensityRatioTerm actualDensityRatioClass
  rw [unitDoubleDensity_eq_ratioError M _ _ _ _ (actualDensityResidue_coprime i)
    (actualDensityResidue_coprime j)]
  ring

attribute [local irreducible] actualDensityPairTerm actualDensityRatioTerm
  actualDensityModulus actualDensityResidue actualDensityWeight

/-- Complete actual zero mode, including its original Phi and both unit restrictions. -/
theorem actualAuxUnitDensity_eq_ratioErrors (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (V : Finset ℕ) (β : ℕ → ℂ) (M : ℝ) :
    actualAuxUnitDensity A e N hN f S T V β short M =
      ∑ i : ActualDensityRoot A e N S T short, ∑ j : ActualDensityRoot A e N S T short,
        actualDensityRatioTerm hN f V β M i j := by
  rw [actualAuxUnitDensity_eq_family]
  unfold actualDensityFamily
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  exact actualDensityPairTerm_eq_ratio hN f V β M i j

end

end Erdos287.PairPrimeMoment
