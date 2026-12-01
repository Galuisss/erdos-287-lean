import Erdos287.RootDistributionReduction.UnitShortEnergy
import Erdos287.RootDistributionReduction.TypeILogInterval

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem unit_mul_eq_iff_inverse (q : ℕ) (c u v : ZMod q) (hu : IsUnit u) :
    u * v = c ↔ c * u⁻¹ = v := by
  rcases hu with ⟨U, rfl⟩
  rw [ZMod.inv_coe_unit]
  have hUI : (U : ZMod q) * (U⁻¹ : (ZMod q)ˣ) = 1 := U.val_inv
  constructor
  · intro h
    rw [← h]
    calc
      _ = v * ((U : ZMod q) * (U⁻¹ : (ZMod q)ˣ)) := by ring
      _ = v := by rw [hUI, mul_one]
  · intro h
    rw [← h]
    calc
      _ = c * ((U : ZMod q) * (U⁻¹ : (ZMod q)ˣ)) := by ring
      _ = c := by rw [hUI, mul_one]

theorem typeIResidueTest_unit_formula (q c u v : ℕ) [NeZero q] (hu : IsUnit (u : ZMod q)) :
    (typeIResidueTest q c v (u : ℤ) : ℂ) =
      (if (c : ZMod q) * (u : ZMod q)⁻¹ = (v : ZMod q) then 1 else 0) -
        (q.totient : ℂ)⁻¹ * (if IsUnit (v : ZMod q) then 1 else 0) := by
  classical
  have hp := unit_mul_eq_iff_inverse q (c : ZMod q) (u : ZMod q) (v : ZMod q) hu
  have hi : IsUnit ((u : ZMod q) * (v : ZMod q)) ↔ IsUnit (v : ZMod q) := hu.mul_left_iff
  simp only [typeIResidueTest, Int.cast_natCast, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, apply_ite, Complex.ofReal_one, Complex.ofReal_zero, hp, hi]
  split_ifs <;> rfl

def unitShortColumn (V : Finset ℕ) (β : ℕ → ℂ) (q c u : ℕ) [NeZero q] : ℂ :=
  ∑ v ∈ V, β v * (typeIResidueTest q c v (u : ℤ) : ℂ)

/-- The literal unit-centered HB short row is the projected residue profile
in the same inverse variable used in the Kloosterman completion. -/
theorem unitShortColumn_eq_profile (V : Finset ℕ) (β : ℕ → ℂ) (q c u : ℕ) [NeZero q]
    (hc : c.Coprime q) :
    unitShortColumn V β q c u =
      if IsUnit (u : ZMod q) then
        unitCenteredShortProfile V β q ((c : ZMod q) * (u : ZMod q)⁻¹) else 0 := by
  classical
  have hcU : IsUnit (c : ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hc
  by_cases hu : IsUnit (u : ZMod q)
  · rw [ite_eq_left hu]
    have hx : IsUnit ((c : ZMod q) * (u : ZMod q)⁻¹) := by
      obtain ⟨U, hU⟩ := hu
      rw [← hU, ZMod.inv_coe_unit]
      exact hcU.mul (U⁻¹).isUnit
    rw [unitCenteredShortProfile, ite_eq_left hx]
    unfold unitShortColumn shortResidueProfile unitShortMean
    simp_rw [typeIResidueTest_unit_formula q c u _ hu, mul_sub]
    rw [sum_sub_distrib]
    congr 1
    · apply sum_congr rfl
      intro v hv
      by_cases hp : (c : ZMod q) * (u : ZMod q)⁻¹ = (v : ZMod q) <;>
        simp only [hp, ite_true, ite_false, mul_one, mul_zero]
    · rw [mul_sum]
      apply sum_congr rfl
      intro v hv
      by_cases hvU : IsUnit (v : ZMod q) <;>
        simp only [hvU, ite_true, ite_false, mul_one, mul_zero] <;> ring
  · rw [ite_eq_right hu]
    unfold unitShortColumn
    apply sum_eq_zero
    intro v hv
    have hprod : ¬IsUnit ((u : ZMod q) * (v : ZMod q)) := by
      intro hh
      exact hu (isUnit_of_mul_isUnit_left hh)
    have hneq : (u : ZMod q) * (v : ZMod q) ≠ (c : ZMod q) := by
      intro he
      exact hprod (he.symm ▸ hcU)
    simp only [typeIResidueTest, Int.cast_natCast, hneq, hprod, ite_false, mul_zero,
      sub_self, Complex.ofReal_zero]

end

end Erdos287.PairPrimeMoment
