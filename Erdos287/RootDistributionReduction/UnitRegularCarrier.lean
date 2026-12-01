import Erdos287.RootDistributionReduction.UnitSectors
import Erdos287.RootDistributionReduction.CompletedPoissonBlock

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

def unitRegularSign (negative : Bool) : ℤ := if negative then -1 else 1

def unitRegularCarrier (negative : Bool) (N M : ℝ) (q₁ q₂ : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact (((DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊).erase 0).filter
    (fun h : ℤ ↦ if negative then h < 0 else 0 < h)) ×ˢ Ioo (0 : ℤ) (Nat.lcm q₁ q₂ : ℤ)

def unitRegularBlock (negative : Bool) (N M : ℝ) (q₁ q₂ : ℕ) (ν : ℕ × ℕ × ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact (unitRegularCarrier negative N M q₁ q₂).filter
    (fun p ↦ geometricFrequencyBoxIndex p.1 p.2 (Nat.lcm q₁ q₂) = ν)

theorem unitRegularCarrier_sign {negative : Bool} {N M : ℝ} {q₁ q₂ : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ unitRegularCarrier negative N M q₁ q₂) :
    unitRegularSign negative * (p.1.natAbs : ℤ) = p.1 := by
  classical
  have hs := (mem_filter.mp (mem_product.mp hp).1).2
  rw [Int.natCast_natAbs]
  cases negative
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs
    simp only [unitRegularSign, Bool.false_eq_true, ↓reduceIte, abs_of_pos hs, one_mul]
  · simp only [Bool.true_eq, ↓reduceIte] at hs
    simp only [unitRegularSign, Bool.true_eq, ↓reduceIte, abs_of_neg hs, neg_mul, one_mul, neg_neg]

theorem unitRegularCarrier_frequency_ne {negative : Bool} {N M : ℝ} {q₁ q₂ : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ unitRegularCarrier negative N M q₁ q₂) : p.1 ≠ 0 :=
  ne_of_mem_erase (mem_filter.mp (mem_product.mp hp).1).1

theorem unitRegularCarrier_b_bounds {negative : Bool} {N M : ℝ} {q₁ q₂ : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ unitRegularCarrier negative N M q₁ q₂) : 0 < p.2 ∧ p.2 < (Nat.lcm q₁ q₂ : ℤ) :=
  mem_Ioo.mp (mem_product.mp hp).2

def unitRegularCoefficient (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V : Finset ℕ) (β : ℕ → ℂ) (p : ℤ × ℤ) : ℂ :=
  (q₁ : ℂ)⁻¹ * (q₂ : ℂ)⁻¹ * unitFrequencyFibreCoefficient q₁ q₂ c₁ c₂ V V β β p.2

/-- The finite carrier keeps the actual reduced-b fibre, both independent
short Fourier columns, and their original conjugation direction. -/
theorem unitPositiveBSum_eq_carrier (negative : Bool) (N M : ℝ)
    (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂] (V : Finset ℕ) (β : ℕ → ℂ) :
    unitPositiveBSum M q₁ q₂ c₁ c₂ V V β β
      (((DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊).erase 0).filter
        (fun h : ℤ ↦ if negative then h < 0 else 0 < h)) =
      ∑ p ∈ unitRegularCarrier negative N M q₁ q₂,
        unitRegularCoefficient q₁ q₂ c₁ c₂ V β p * (M / (Nat.lcm q₁ q₂ : ℝ) : ℂ) *
          𝓕 (DICutoff.schwartzPhi DICutoff.order) (M * (p.1 : ℝ) / (Nat.lcm q₁ q₂ : ℝ)) *
            Kloosterman.sum (Nat.lcm q₁ q₂) (p.1 : ZMod (Nat.lcm q₁ q₂)) (p.2 : ZMod (Nat.lcm q₁ q₂)) := by
  classical
  simp only [unitPositiveBSum, unitRegularCarrier, sum_product, unitRegularCoefficient, mul_sum]
  apply sum_congr rfl
  intro h hh
  apply sum_congr rfl
  intro b hb
  rw [show M / (Nat.lcm q₁ q₂ : ℝ) * (h : ℝ) = M * h / (Nat.lcm q₁ q₂ : ℝ) by ring]
  ring

theorem unitRegularBlock_eq_native (negative : Bool) (N M : ℝ)
    (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂] (V : Finset ℕ) (β : ℕ → ℂ) (ν : ℕ × ℕ × ℕ) :
    (∑ p ∈ unitRegularBlock negative N M q₁ q₂ ν,
      unitRegularCoefficient q₁ q₂ c₁ c₂ V β p * (M / (Nat.lcm q₁ q₂ : ℝ) : ℂ) *
        𝓕 (DICutoff.schwartzPhi DICutoff.order) (M * (p.1 : ℝ) / (Nat.lcm q₁ q₂ : ℝ)) *
          Kloosterman.sum (Nat.lcm q₁ q₂) (p.1 : ZMod (Nat.lcm q₁ q₂)) (p.2 : ZMod (Nat.lcm q₁ q₂))) =
      poissonBlockKloostermanSum (unitRegularBlock negative N M q₁ q₂ ν)
        (unitRegularCoefficient q₁ q₂ c₁ c₂ V β) DICutoff.order M (unitRegularSign negative)
        (fun p ↦ p.1.natAbs) (fun p ↦ p.2.toNat) (fun _ ↦ Nat.lcm q₁ q₂) := by
  classical
  unfold poissonBlockKloostermanSum
  apply sum_congr rfl
  intro p hp
  have hcarrier := (mem_filter.mp hp).1
  have hs := unitRegularCarrier_sign hcarrier
  have hb := (unitRegularCarrier_b_bounds hcarrier).1.le
  have hbi : (p.2.toNat : ℤ) = p.2 := Int.toNat_of_nonneg hb
  have hz : ((p.2.toNat : ℕ) : ZMod (Nat.lcm q₁ q₂)) = (p.2 : ZMod (Nat.lcm q₁ q₂)) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ ↦ (z : ZMod (Nat.lcm q₁ q₂))) hbi
  have hhs : (unitRegularSign negative : ZMod (Nat.lcm q₁ q₂)) *
      (p.1.natAbs : ZMod (Nat.lcm q₁ q₂)) = (p.1 : ZMod (Nat.lcm q₁ q₂)) := by
    simpa only [Int.cast_mul, Int.cast_natCast] using
      congrArg (fun z : ℤ ↦ (z : ZMod (Nat.lcm q₁ q₂))) hs
  rw [hs, hz, hhs]
  dsimp only
  push_cast
  rfl

attribute [local irreducible] sieveDimension M26 DICutoff.order

/-- Every true positive-b geometric block has the source support window at
the full finite Poisson height. No small-frequency cutoff is needed. -/
theorem unitRegularBlock_Y_large_M26 {negative : Bool} {N M : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hM : N ^ (1 / 10 : ℝ) ≤ M) (hL : N ^ (1 / 10 : ℝ) ≤ (Nat.lcm q₁ q₂ : ℝ))
    {ν : ℕ × ℕ × ℕ} {p : ℤ × ℤ} (hp : p ∈ unitRegularBlock negative N M q₁ q₂ ν) :
    100 * Real.exp 3 ≤ poissonBlockY ((2 : ℝ) ^ ν.1) ((2 : ℝ) ^ ν.2.1) ((2 : ℝ) ^ ν.2.2) := by
  classical
  have hcarrier := (mem_filter.mp hp).1
  have hν := (mem_filter.mp hp).2
  have hh := unitRegularCarrier_frequency_ne hcarrier
  have hb := unitRegularCarrier_b_bounds hcarrier
  rw [← poissonDyadicY_fixed_on_box hν]
  apply poissonDyadicY_large_of_small_argument (Int.natAbs_ne_zero.mpr hh)
    (Nat.ne_zero_of_lt (Int.pos_iff_toNat_pos.mp hb.1)) (NeZero.ne _)
  have htrace := trace_argument_strong_of_height
    (show (0 : ℝ) < Nat.lcm q₁ q₂ by exact_mod_cast NeZero.pos (Nat.lcm q₁ q₂))
    (finite_root_frequency_abs_le (pos_of_M26_quarter_le hN) q₁ q₂
      (mem_erase.mp (mem_filter.mp (mem_product.mp hcarrier).1).1).2)
    hb.1.le (by exact_mod_cast hb.2.le)
    (doubleRootHeight_trace_strong_budget_M26 hN q₁ q₂ hM hL)
  have hbcast : (p.2.toNat : ℝ) = (p.2 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hb.1.le
  have hhcast : (p.1.natAbs : ℝ) = |(p.1 : ℝ)| := by simp
  have hbR : (0 : ℝ) ≤ p.2 := by exact_mod_cast hb.1.le
  simpa only [hhcast, hbcast, abs_mul, abs_of_nonneg hbR] using htrace

end

end Erdos287.PairPrimeMoment
