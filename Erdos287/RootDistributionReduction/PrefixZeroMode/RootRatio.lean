import Erdos287.RootDistributionReduction.UnitZeroProjection
import Erdos287.RootDistributionReduction.SharedRootModulus
import Erdos287.RootDistributionReduction.PrefixZeroMode.RatioAbel

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage
open scoped Classical

attribute [local instance] lcmNeZero

theorem totient_lcm_mul_totient_gcd (a b : ℕ) :
    (Nat.lcm a b).totient * (Nat.gcd a b).totient = a.totient * b.totient := by
  let f : ArithmeticFunction ℕ := ⟨Nat.totient, Nat.totient_zero⟩
  have hf : f.IsMultiplicative := ⟨Nat.totient_one, fun h ↦ Nat.totient_mul h⟩
  exact hf.lcm_apply_mul_gcd_apply

theorem pairedResiduePhase_zero (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) :
    pairedResiduePhase q₁ q₂ c₁ c₂ m n 0 =
      if m.Coprime q₁ ∧ n.Coprime q₂ ∧
        longInverseResidue q₁ c₁ m ≡ longInverseResidue q₂ c₂ n [MOD Nat.gcd q₁ q₂]
      then 1 else 0 := by
  unfold pairedResiduePhase
  simp only [Int.cast_zero, zero_mul, AddChar.map_zero_eq_one]
  have he (u : ZMod (Nat.lcm q₁ q₂)) := double_product_indicator q₁ q₂ c₁ c₂ m n
    hc₁ hc₂ (u.val : ℤ) 1
  simp only [Int.cast_natCast] at he
  simp_rw [he]
  by_cases hv : m.Coprime q₁ ∧ n.Coprime q₂
  · simp only [ite_eq_left hv]
    by_cases hcomp : longInverseResidue q₁ c₁ m ≡ longInverseResidue q₂ c₂ n [MOD Nat.gcd q₁ q₂]
    · have hyes : m.Coprime q₁ ∧ n.Coprime q₂ ∧
          longInverseResidue q₁ c₁ m ≡ longInverseResidue q₂ c₂ n [MOD Nat.gcd q₁ q₂] :=
        ⟨hv.1, hv.2, hcomp⟩
      simp only [dite_eq_left hcomp, ite_eq_left hyes]
      let a := mergedRootResidue q₁ q₂ (longInverseResidue q₁ c₁ m) (longInverseResidue q₂ c₂ n) hcomp
      have heq (u : ZMod (Nat.lcm q₁ q₂)) :
          ((u.val : ℤ) ≡ (a : ℤ) [ZMOD Nat.lcm q₁ q₂]) ↔ u = (a : ZMod (Nat.lcm q₁ q₂)) := by
        rw [Int.natCast_modEq_iff, ← ZMod.natCast_eq_natCast_iff u.val a (Nat.lcm q₁ q₂)]
        simp only [ZMod.natCast_zmod_val]
      change (∑ u : ZMod (Nat.lcm q₁ q₂), if ((u.val : ℤ) ≡ (a : ℤ) [ZMOD Nat.lcm q₁ q₂]) then (1 : ℂ) else 0) = 1
      simp only [heq]
      simp
    · simp [hcomp]
  · have hnot : ¬(m.Coprime q₁ ∧ n.Coprime q₂ ∧
        longInverseResidue q₁ c₁ m ≡ longInverseResidue q₂ c₂ n [MOD Nat.gcd q₁ q₂]) :=
      fun h ↦ hv ⟨h.1, h.2.1⟩
    simp [hv, hnot]

theorem unitRawCompletedRootPair_eq_inverse_ratio (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    unitRawCompletedRootPair q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ =
      ∑ m ∈ V₁, ∑ n ∈ V₂,
        if m.Coprime q₁ ∧ n.Coprime q₂ ∧
          longInverseResidue q₁ c₁ m ≡ longInverseResidue q₂ c₂ n [MOD Nat.gcd q₁ q₂]
        then β₁ m * star (β₂ n) else 0 := by
  have h := pairedResiduePhase_weighted q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂ 0
  simp only [completedRootPair, Int.cast_zero, zero_mul, AddChar.map_zero_eq_one, one_mul] at h
  unfold unitRawCompletedRootPair
  rw [← h]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  rw [pairedResiduePhase_zero q₁ q₂ c₁ c₂ m n hc₁ hc₂]
  split_ifs <;> simp

theorem unitShortMean_eq_coprimeMass (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) :
    unitShortMean V β q = coprimeMass V β q / (q.totient : ℂ) := by
  simp only [unitShortMean, coprimeMass, ZMod.isUnit_iff_coprime, div_eq_mul_inv, mul_comm]

/-- The true centered h=0 term is the exact inverse-ratio discrepancy at gcd(q₁,q₂). -/
theorem unitCompletedRootPair_zero_inverse_ratio (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    unitCompletedRootPair q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ 0 =
      (∑ m ∈ V₁, ∑ n ∈ V₂,
        if m.Coprime q₁ ∧ n.Coprime q₂ ∧
          longInverseResidue q₁ c₁ m ≡ longInverseResidue q₂ c₂ n [MOD Nat.gcd q₁ q₂]
        then β₁ m * star (β₂ n) else 0) -
      coprimeMass V₁ β₁ q₁ * coprimeMass V₂ (fun n ↦ star (β₂ n)) q₂ /
        ((Nat.gcd q₁ q₂).totient : ℂ) := by
  rw [unitCompletedRootPair_zero_mode q₁ q₂ c₁ c₂ hc₁ hc₂,
    unitRawCompletedRootPair_eq_inverse_ratio q₁ q₂ c₁ c₂ hc₁ hc₂,
    ← unitShortMean_star, unitShortMean_eq_coprimeMass, unitShortMean_eq_coprimeMass]
  congr 1
  have h₁ : (q₁.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q₁)).ne'
  have h₂ : (q₂.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q₂)).ne'
  have hg : ((Nat.gcd q₁ q₂).totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left q₂ (NeZero.pos q₁))).ne'
  have hφ : ((Nat.lcm q₁ q₂).totient : ℂ) * (Nat.gcd q₁ q₂).totient = q₁.totient * q₂.totient := by
    exact_mod_cast totient_lcm_mul_totient_gcd q₁ q₂
  have hid : ((Nat.lcm q₁ q₂).totient : ℂ) / ((q₁.totient : ℂ) * q₂.totient) =
      1 / ((Nat.gcd q₁ q₂).totient : ℂ) := by
    apply (div_eq_div_iff (mul_ne_zero h₁ h₂) hg).mpr
    simpa only [one_mul] using hφ
  calc
    _ = (coprimeMass V₁ β₁ q₁ * coprimeMass V₂ (fun n ↦ star (β₂ n)) q₂) *
        (((Nat.lcm q₁ q₂).totient : ℂ) / ((q₁.totient : ℂ) * q₂.totient)) := by ring
    _ = _ := by rw [hid]; ring

end

end Erdos287.PairPrimeMoment
