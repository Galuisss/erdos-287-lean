import Erdos287.RootDistributionReduction.UnitShortColumn
import Erdos287.RootDistributionReduction.UnitDoubleCompletion
import Erdos287.RootDistributionReduction.DoubleRootCompletion

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local instance] lcmNeZero

theorem unitShortColumn_congr (V : Finset ℕ) (β : ℕ → ℂ) (q c u v : ℕ) [NeZero q]
    (h : (u : ZMod q) = (v : ZMod q)) :
    unitShortColumn V β q c u = unitShortColumn V β q c v := by
  simp only [unitShortColumn, typeIResidueTest, Int.cast_natCast, h]

theorem unitShortColumn_star (V : Finset ℕ) (β : ℕ → ℂ) (q c u : ℕ) [NeZero q] :
    unitShortColumn V (fun v ↦ star (β v)) q c u = star (unitShortColumn V β q c u) := by
  simp only [unitShortColumn, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]

theorem unitShortColumn_at_unit (V : Finset ℕ) (β : ℕ → ℂ) (q Q c : ℕ)
    [NeZero q] [NeZero Q] (hq : q ∣ Q) (hc : c.Coprime q) (u : (ZMod Q)ˣ) :
    unitShortColumn V β q c u.val.val =
      unitCenteredShortProfile V β q ((c : ZMod q) *
        (ZMod.castHom hq (ZMod q)) (↑u⁻¹ : ZMod Q)) := by
  let f := ZMod.castHom hq (ZMod q)
  let U := Units.map f.toMonoidHom u
  have hu : (u.val.val : ZMod q) = (U : ZMod q) := by
    change (u.val.val : ZMod q) = f (u : ZMod Q)
    have hh := congrArg f (ZMod.natCast_zmod_val (u : ZMod Q))
    simpa only [map_natCast] using hh
  rw [unitShortColumn_eq_profile V β q c u.val.val hc, hu, ite_eq_left U.isUnit,
    ZMod.inv_coe_unit]
  rfl

def unitPairResidueWeight (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (z : ZMod (Nat.lcm q₁ q₂)) : ℂ :=
  unitShortColumn V₁ β₁ q₁ c₁ z.val * star (unitShortColumn V₂ β₂ q₂ c₂ z.val)

theorem unitPairResidueWeight_nonunit (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (z : ZMod (Nat.lcm q₁ q₂))
    (hz : ¬IsUnit z) : unitPairResidueWeight q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ z = 0 := by
  classical
  have hn : ¬(IsUnit (z.val : ZMod q₁) ∧ IsUnit (z.val : ZMod q₂)) := by
    intro h
    have hc := ((ZMod.isUnit_iff_coprime z.val q₁).mp h.1).mul_right
      ((ZMod.isUnit_iff_coprime z.val q₂).mp h.2)
    have hL := Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul q₁ q₂) hc
    exact hz (by simpa only [ZMod.natCast_zmod_val] using
      (ZMod.isUnit_iff_coprime z.val (Nat.lcm q₁ q₂)).mpr hL)
  rw [unitPairResidueWeight, unitShortColumn_eq_profile _ _ _ _ _ hc₁,
    unitShortColumn_eq_profile _ _ _ _ _ hc₂]
  by_cases h₁ : IsUnit (z.val : ZMod q₁)
  · have h₂ : ¬IsUnit (z.val : ZMod q₂) := fun h ↦ hn ⟨h₁, h⟩
    rw [ite_eq_right h₂, star_zero, mul_zero]
  · rw [ite_eq_right h₁, zero_mul]

theorem unitPairResidueWeight_periodic (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (u : ℕ) :
    unitPairResidueWeight q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ (u : ZMod (Nat.lcm q₁ q₂)) =
      unitShortColumn V₁ β₁ q₁ c₁ u * star (unitShortColumn V₂ β₂ q₂ c₂ u) := by
  have hcast (q : ℕ) [NeZero q] (hq : q ∣ Nat.lcm q₁ q₂) :
      (((u : ZMod (Nat.lcm q₁ q₂)).val : ℕ) : ZMod q) = (u : ZMod q) := by
    have hh := congrArg (ZMod.castHom hq (ZMod q))
      (ZMod.natCast_zmod_val (u : ZMod (Nat.lcm q₁ q₂)))
    simpa only [map_natCast] using hh
  rw [unitPairResidueWeight, unitShortColumn_congr _ _ q₁ c₁ _ u
    (hcast q₁ (Nat.dvd_lcm_left q₁ q₂)), unitShortColumn_congr _ _ q₂ c₂ _ u
    (hcast q₂ (Nat.dvd_lcm_right q₁ q₂))]

theorem unitPairResidueWeight_phase (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (h : ℤ) :
    (∑ z : ZMod (Nat.lcm q₁ q₂), ZMod.stdAddChar ((h : ZMod (Nat.lcm q₁ q₂)) * z) *
      unitPairResidueWeight q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ z) =
      unitCompletedRootPair q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h := by
  rw [sum_zmod_eq_sum_units]
  · unfold unitCompletedRootPair
    apply sum_congr (by ext u; simp)
    intro u hu
    rw [unitPairResidueWeight, unitShortColumn_at_unit _ _ _ _ _
      (Nat.dvd_lcm_left q₁ q₂) hc₁, ← unitShortColumn_star,
      unitShortColumn_at_unit _ _ _ _ _ (Nat.dvd_lcm_right q₁ q₂) hc₂]
    ring
  · intro z hz
    rw [unitPairResidueWeight_nonunit _ _ _ _ hc₁ hc₂ _ _ _ _ z hz, mul_zero]

end

end Erdos287.PairPrimeMoment
