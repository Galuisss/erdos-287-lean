import Erdos287.RootDistributionReduction.ModerateTypeI.Poisson
import Erdos287.RootDistributionReduction.UnitPeriodicTail

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem unitSingleCompletedRoot_zero (q c : ℕ) [NeZero q] (hc : c.Coprime q)
    (V : Finset ℕ) (β : ℕ → ℂ) : unitSingleCompletedRoot q c V β 0 = 0 := by
  classical
  simp only [unitSingleCompletedRoot, Int.cast_zero, zero_mul,
    AddChar.map_zero_eq_one, one_mul]
  let C := ZMod.unitOfCoprime c hc
  have he : (∑ u : (ZMod q)ˣ,
      unitCenteredShortProfile V β q ((c : ZMod q) * (↑u⁻¹ : ZMod q))) =
      ∑ u : (ZMod q)ˣ, unitCenteredShortProfile V β q (u : ZMod q) := by
    have hh := Equiv.sum_comp ((Equiv.inv (ZMod q)ˣ).trans (Equiv.mulLeft C))
      (fun u : (ZMod q)ˣ ↦ unitCenteredShortProfile V β q (u : ZMod q))
    change (∑ u : (ZMod q)ˣ, unitCenteredShortProfile V β q (↑(C * u⁻¹) : ZMod q)) =
      ∑ u : (ZMod q)ˣ, unitCenteredShortProfile V β q (u : ZMod q) at hh
    simpa only [Units.val_mul, C, ZMod.coe_unitOfCoprime] using hh
  rw [he, ← sum_zmod_eq_sum_units q _ (fun z hz ↦ by
    rw [unitCenteredShortProfile, ite_eq_right hz])]
  exact sum_unitCenteredShortProfile V β q

theorem unitSingleRootFrequency_zero (M : ℝ) (q c : ℕ) [NeZero q] (hc : c.Coprime q)
    (V : Finset ℕ) (β : ℕ → ℂ) : unitSingleRootFrequency M q c V β 0 = 0 := by
  rw [unitSingleRootFrequency, unitSingleCompletedRoot_zero q c hc, mul_zero]

theorem unitSingleCutoffCount_eq_periodic (M : ℝ) (q c : ℕ) [NeZero q]
    (V : Finset ℕ) (β : ℕ → ℂ) :
    unitSingleCutoffCount M q c V β = periodicCutoffCount M q (unitSingleResidueWeight q c V β) := by
  unfold unitSingleCutoffCount periodicCutoffCount unitSingleResidueWeight
  apply sum_congr rfl
  intro u hu
  rw [unitShortColumn_congr _ _ q c _ u (ZMod.natCast_zmod_val _)]

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem unitSingleCutoffCount_tail_M26 {N M : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N)
    (q c : ℕ) [NeZero q] (hc : c.Coprime q) (V : Finset ℕ) (β : ℕ → ℂ) :
    ‖unitSingleCutoffCount M q c V β -
      (∑ h ∈ (DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q 1⌋₊).erase 0,
        unitSingleRootFrequency M q c V β h)‖ ≤
      (2 * (q : ℝ) * ∑ v ∈ V, ‖β v‖) * N ^ (-90 : ℝ) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hnonunit : ∀ z : ZMod q, ¬IsUnit z → unitSingleResidueWeight q c V β z = 0 := by
    intro z hz
    rw [unitSingleResidueWeight, unitShortColumn_eq_profile _ _ _ _ _ hc,
      ZMod.natCast_zmod_val, ite_eq_right hz]
  have hb := unit_supported_periodic_cutoff_tail_M26 hN hM hMN q
    (unitSingleResidueWeight q c V β) hnonunit
  have he (h : ℤ) : periodicCutoffFrequency M q (unitSingleResidueWeight q c V β) h =
      unitSingleRootFrequency M q c V β h := by
    rw [periodicCutoffFrequency, unitSingleResidueWeight_phase q c hc]
    rfl
  rw [← unitSingleCutoffCount_eq_periodic] at hb
  simp only [he] at hb
  have hsum : (∑ h ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q 1⌋₊,
      unitSingleRootFrequency M q c V β h) =
      ∑ h ∈ (DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q 1⌋₊).erase 0,
        unitSingleRootFrequency M q c V β h := by
    rw [← add_sum_erase _ _ (by simp : (0 : ℤ) ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q 1⌋₊),
      unitSingleRootFrequency_zero M q c hc, zero_add]
  rw [hsum] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ _z : ZMod q, 2 * ∑ v ∈ V, ‖β v‖ :=
      sum_le_sum (fun z hz ↦ unitShortColumn_norm_le V β q c z.val hc)
    _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; ring

end

end Erdos287.PairPrimeMoment
