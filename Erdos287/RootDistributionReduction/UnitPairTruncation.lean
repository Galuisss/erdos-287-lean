import Erdos287.RootDistributionReduction.UnitPeriodicTail
import Erdos287.RootDistributionReduction.CutoffArgumentWindow

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

def unitDoubleDensity (M : ℝ) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) : ℂ :=
  (M / (Nat.lcm q₁ q₂ : ℝ) : ℂ) *
    (∫ x : ℝ, DICutoff.schwartzPhi DICutoff.order x) *
      unitCompletedRootPair q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ 0

theorem unitDoubleRootFrequency_zero (M : ℝ) (q₁ q₂ c₁ c₂ : ℕ)
    [NeZero q₁] [NeZero q₂] (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    unitDoubleRootFrequency M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ 0 =
      unitDoubleDensity M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ := by
  simp only [unitDoubleRootFrequency, unitDoubleDensity, Int.cast_zero, mul_zero, Poisson.fourier_zero]

theorem unitDoubleFrequency_finite_split (N M : ℝ) (q₁ q₂ c₁ c₂ : ℕ)
    [NeZero q₁] [NeZero q₂] (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    (∑ h ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊,
      unitDoubleRootFrequency M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h) =
      unitDoubleDensity M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ +
        ∑ h ∈ (DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊).erase 0,
          unitDoubleRootFrequency M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h := by
  classical
  have he := (add_sum_erase (DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊)
    (fun h ↦ unitDoubleRootFrequency M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h)
    (by simp : (0 : ℤ) ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊)).symm
  simpa only [unitDoubleRootFrequency_zero] using he

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem unitDoubleCutoffCount_truncated_M26 {N M : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N)
    (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (hq₁ : (q₁ : ℝ) ≤ N ^ 3) (hq₂ : (q₂ : ℝ) ≤ N ^ 3)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    ‖unitDoubleCutoffCount M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ -
      (unitDoubleDensity M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ +
        ∑ h ∈ (DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊).erase 0,
          unitDoubleRootFrequency M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h)‖ ≤
      N ^ (-83 : ℝ) * (∑ v ∈ V₁, ‖β₁ v‖) * ∑ v ∈ V₂, ‖β₂ v‖ := by
  have hN0 := pos_of_M26_quarter_le hN
  have h4 : (4 : ℝ) ≤ N := by
    have hv := log_scale_lower_M26 hN
    have hl := Real.log_le_self hN0.le
    linarith only [hv, hl]
  have hL : (Nat.lcm q₁ q₂ : ℝ) ≤ N ^ (6 : ℕ) := by
    calc
      _ ≤ (q₁ : ℝ) * q₂ := by exact_mod_cast Nat.lcm_le_mul (NeZero.pos q₁) (NeZero.pos q₂)
      _ ≤ N ^ (3 : ℕ) * N ^ (3 : ℕ) := mul_le_mul hq₁ hq₂ (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hcoeff : 4 * (Nat.lcm q₁ q₂ : ℝ) * N ^ (-90 : ℝ) ≤ N ^ (-83 : ℝ) := by
    calc
      _ ≤ (N * N ^ (6 : ℕ)) * N ^ (-90 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h4 hL (Nat.cast_nonneg _) hN0.le) (by positivity)
      _ = _ := by
        nth_rw 1 [← Real.rpow_one N]
        rw [← Real.rpow_natCast, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
        norm_num
  rw [← unitDoubleFrequency_finite_split]
  apply (unitDoubleCutoffCount_tail_bound_M26 hN hM hMN q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂).trans
  calc
    _ = (4 * (Nat.lcm q₁ q₂ : ℝ) * N ^ (-90 : ℝ)) *
        ((∑ v ∈ V₁, ‖β₁ v‖) * ∑ v ∈ V₂, ‖β₂ v‖) := by ring
    _ ≤ N ^ (-83 : ℝ) * ((∑ v ∈ V₁, ‖β₁ v‖) * ∑ v ∈ V₂, ‖β₂ v‖) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = _ := by ring

end

end Erdos287.PairPrimeMoment
