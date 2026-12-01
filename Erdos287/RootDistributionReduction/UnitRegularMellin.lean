import Erdos287.RootDistributionReduction.UnitRegularCarrier
import Erdos287.RootDistributionReduction.PoissonSourceMellin

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

theorem unitRegularBlock_rectangular {negative : Bool} {N M : ℝ} {q₁ q₂ : ℕ}
    [NeZero q₁] [NeZero q₂] {ν : ℕ × ℕ × ℕ} {p : ℤ × ℤ}
    (hp : p ∈ unitRegularBlock negative N M q₁ q₂ ν) :
    (p.1.natAbs : ℝ) ∈ Set.Icc ((2 : ℝ) ^ ν.1) (2 * (2 : ℝ) ^ ν.1) ∧
      (p.2.toNat : ℝ) ∈ Set.Icc ((2 : ℝ) ^ ν.2.1) (2 * (2 : ℝ) ^ ν.2.1) ∧
        (Nat.lcm q₁ q₂ : ℝ) ∈ Set.Icc ((2 : ℝ) ^ ν.2.2) (2 * (2 : ℝ) ^ ν.2.2) := by
  classical
  have hcarrier := (mem_filter.mp hp).1
  have hb := (unitRegularCarrier_b_bounds hcarrier).1
  have hr := geometricFrequencyBox_rectangular (unitRegularCarrier_frequency_ne hcarrier) hb
    (NeZero.ne (Nat.lcm q₁ q₂)) (mem_filter.mp hp).2
  have hhcast : (p.1.natAbs : ℝ) = |(p.1 : ℝ)| := by simp
  have hbcast : (p.2.toNat : ℝ) = (p.2 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hb.le
  simpa only [hhcast, hbcast] using hr

/-- Exact finite dyadic regrouping of the original signed positive-b sum. -/
theorem unitPositiveBSum_dyadic_native (negative : Bool) (N M : ℝ)
    (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂] (V : Finset ℕ) (β : ℕ → ℂ) :
    unitPositiveBSum M q₁ q₂ c₁ c₂ V V β β
      (((DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊).erase 0).filter
        (fun h : ℤ ↦ if negative then h < 0 else 0 < h)) =
      ∑ ν ∈ (unitRegularCarrier negative N M q₁ q₂).image
          (fun p ↦ geometricFrequencyBoxIndex p.1 p.2 (Nat.lcm q₁ q₂)),
        poissonBlockKloostermanSum (unitRegularBlock negative N M q₁ q₂ ν)
          (unitRegularCoefficient q₁ q₂ c₁ c₂ V β) DICutoff.order M (unitRegularSign negative)
          (fun p ↦ p.1.natAbs) (fun p ↦ p.2.toNat) (fun _ ↦ Nat.lcm q₁ q₂) := by
  classical
  rw [unitPositiveBSum_eq_carrier]
  rw [sum_geometricFrequencyBoxes (unitRegularCarrier negative N M q₁ q₂)
    (fun p ↦ p.1) (fun p ↦ p.2) (fun _ ↦ Nat.lcm q₁ q₂)]
  apply sum_congr rfl
  intro ν hν
  exact unitRegularBlock_eq_native negative N M q₁ q₂ c₁ c₂ V β ν

def unitRegularSourceTest (negative : Bool) (M : ℝ) (ν : ℕ × ℕ × ℕ)
    (hY : 100 * Real.exp 3 ≤ poissonBlockY ((2 : ℝ) ^ ν.1) ((2 : ℝ) ^ ν.2.1) ((2 : ℝ) ^ ν.2.2))
    (ξ : ℂ) : BesselTransform.LogTest
      (poissonBlockY ((2 : ℝ) ^ ν.1) ((2 : ℝ) ^ ν.2.1) ((2 : ℝ) ^ ν.2.2)) :=
  poissonMellinSource DICutoff.order
    (poissonBlockFrequency (M * unitRegularSign negative) ((2 : ℝ) ^ ν.1) ((2 : ℝ) ^ ν.2.1) /
      poissonBlockY ((2 : ℝ) ^ ν.1) ((2 : ℝ) ^ ν.2.1) ((2 : ℝ) ^ ν.2.2))
    (poissonBlockY ((2 : ℝ) ^ ν.1) ((2 : ℝ) ^ ν.2.1) ((2 : ℝ) ^ ν.2.2)) hY ξ

/-- Both short columns are the literal unit-projected Fourier columns in
the fibre coefficient; the source depends only on the true dyadic block. -/
theorem unitRegularBlock_mellin_source (negative : Bool) (N M : ℝ)
    (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂] (V : Finset ℕ) (β : ℕ → ℂ) (ν : ℕ × ℕ × ℕ)
    (hY : 100 * Real.exp 3 ≤ poissonBlockY ((2 : ℝ) ^ ν.1) ((2 : ℝ) ^ ν.2.1) ((2 : ℝ) ^ ν.2.2)) :
    poissonBlockKloostermanSum (unitRegularBlock negative N M q₁ q₂ ν)
      (unitRegularCoefficient q₁ q₂ c₁ c₂ V β) DICutoff.order M (unitRegularSign negative)
      (fun p ↦ p.1.natAbs) (fun p ↦ p.2.toNat) (fun _ ↦ Nat.lcm q₁ q₂) =
      (M : ℂ) * ∫ ξ : ℂ, ∑ p ∈ unitRegularBlock negative N M q₁ q₂ ν,
        (unitRegularCoefficient q₁ q₂ c₁ c₂ V β p *
          geometricMellinPhase ξ.im ((p.1.natAbs : ℝ) / (2 : ℝ) ^ ν.1)) *
          geometricMellinPhase (-ξ.im) ((p.2.toNat : ℝ) / (2 : ℝ) ^ ν.2.1) *
            ((1 / (Nat.lcm q₁ q₂ : ℂ)) * Kloosterman.sum (Nat.lcm q₁ q₂)
              ((unitRegularSign negative : ZMod (Nat.lcm q₁ q₂)) * (p.1.natAbs : ZMod (Nat.lcm q₁ q₂)))
                (p.2.toNat : ZMod (Nat.lcm q₁ q₂))) *
                  (unitRegularSourceTest negative M ν hY ξ).physical
                    (4 * Real.pi * Real.sqrt ((p.1.natAbs : ℝ) * p.2.toNat) / (Nat.lcm q₁ q₂ : ℝ)) := by
  apply poissonBlockKloostermanSum_source
    (unitRegularBlock negative N M q₁ q₂ ν) (unitRegularCoefficient q₁ q₂ c₁ c₂ V β)
    DICutoff.order M (unitRegularSign negative) (fun p ↦ p.1.natAbs) (fun p ↦ p.2.toNat)
    (fun _ ↦ Nat.lcm q₁ q₂) (by positivity) (by positivity) (by positivity)
    (fun p hp ↦ (unitRegularBlock_rectangular hp).1)
    (fun p hp ↦ (unitRegularBlock_rectangular hp).2.1)
    (fun p hp ↦ (unitRegularBlock_rectangular hp).2.2) hY

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem unitRegularSourceTest_window_M26 {negative : Bool} {N M : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hM : N ^ (1 / 10 : ℝ) ≤ M) (hL : N ^ (1 / 10 : ℝ) ≤ (Nat.lcm q₁ q₂ : ℝ))
    {ν : ℕ × ℕ × ℕ} (hν : ν ∈ (unitRegularCarrier negative N M q₁ q₂).image
      (fun p ↦ geometricFrequencyBoxIndex p.1 p.2 (Nat.lcm q₁ q₂))) :
    100 * Real.exp 3 ≤ poissonBlockY ((2 : ℝ) ^ ν.1) ((2 : ℝ) ^ ν.2.1) ((2 : ℝ) ^ ν.2.2) := by
  classical
  obtain ⟨p, hp, he⟩ := mem_image.mp hν
  exact unitRegularBlock_Y_large_M26 hN q₁ q₂ hM hL (mem_filter.mpr ⟨hp, he⟩)

/-- Full-frequency pointwise source (6) on the original finite Type II carrier. -/
theorem unitRegularSourceTest_budget_M26 {N M : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (negative : Bool) (ν : ℕ × ℕ × ℕ)
    (hY : 100 * Real.exp 3 ≤ poissonBlockY ((2 : ℝ) ^ ν.1) ((2 : ℝ) ^ ν.2.1) ((2 : ℝ) ^ ν.2.2)) (ξ : ℂ) :
    BesselTransform.derivativeBudget (unitRegularSourceTest negative M ν hY ξ) ≤
      N ^ (40 * DITail.omega) * min 1 (((2 * (2 : ℝ) ^ ν.2.2 / M) / (2 : ℝ) ^ ν.1) ^ 2) /
        ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2)) := by
  exact poissonBlockSource_natural_budget_M26 hN hM (by positivity) (by positivity) (by positivity)
    (unitRegularSign negative) (by cases negative <;> simp [unitRegularSign]) hY ξ

end

end Erdos287.PairPrimeMoment
