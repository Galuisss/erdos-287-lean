import Erdos287.RootDistributionReduction.FiniteGroupMean
import Erdos287.RootDistributionReduction.UnitDoubleCompletion
import Erdos287.RootDistributionReduction.DoubleRootCompletion

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem unitResidues_sum_units (q : ℕ) [NeZero q] (F : ZMod q → ℂ) :
    (∑ x ∈ unitResidues q, F x) = ∑ u : (ZMod q)ˣ, F (u : ZMod q) := by
  classical
  have h := sum_zmod_eq_sum_units q (fun x ↦ if IsUnit x then F x else 0)
    (fun x hx ↦ ite_eq_right hx)
  simpa only [unitResidues, sum_filter, Units.isUnit, ite_true] using h

theorem sum_units_inverse_translate (q c : ℕ) [NeZero q] (hc : c.Coprime q)
    (F : ZMod q → ℂ) :
    (∑ u : (ZMod q)ˣ, F ((c : ZMod q) * (↑u⁻¹ : ZMod q))) =
      ∑ u : (ZMod q)ˣ, F (u : ZMod q) := by
  classical
  let C := ZMod.unitOfCoprime c hc
  have hh := Equiv.sum_comp ((Equiv.inv (ZMod q)ˣ).trans (Equiv.mulLeft C))
    (fun u : (ZMod q)ˣ ↦ F (u : ZMod q))
  change (∑ u : (ZMod q)ˣ, F (↑(C * u⁻¹) : ZMod q)) = ∑ u : (ZMod q)ˣ, F (u : ZMod q) at hh
  simpa only [Units.val_mul, C, ZMod.coe_unitOfCoprime] using hh

theorem unit_inverse_translate_lift_mean (q Q c : ℕ) [NeZero q] [NeZero Q]
    (hqQ : q ∣ Q) (hc : c.Coprime q) (F : ZMod q → ℂ) :
    (Q.totient : ℂ)⁻¹ *
      (∑ u : (ZMod Q)ˣ, F ((c : ZMod q) * (ZMod.castHom hqQ (ZMod q)) (↑u⁻¹ : ZMod Q))) =
        (q.totient : ℂ)⁻¹ * ∑ v : (ZMod q)ˣ, F (v : ZMod q) := by
  classical
  have h := finite_group_surjective_mean (ZMod.unitsMap hqQ) (ZMod.unitsMap_surjective hqQ)
    (fun v : (ZMod q)ˣ ↦ F ((c : ZMod q) * (↑v⁻¹ : ZMod q)))
  have he (u : (ZMod Q)ˣ) :
      F ((c : ZMod q) * (ZMod.castHom hqQ (ZMod q)) (↑u⁻¹ : ZMod Q)) =
        F ((c : ZMod q) * (↑((ZMod.unitsMap hqQ u)⁻¹) : ZMod q)) := by
    rw [← map_inv]
    rfl
  simp_rw [← he] at h
  simpa only [ZMod.card_units_eq_totient, sum_units_inverse_translate q c hc F] using h

theorem unitShortMean_eq_units_average (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) [NeZero q] :
    unitShortMean V β q = (q.totient : ℂ)⁻¹ * ∑ u : (ZMod q)ˣ,
      shortResidueProfile V β q (u : ZMod q) := by
  rw [← unitResidues_sum_units, sum_unit_shortResidueProfile]
  unfold unitShortMean
  congr 1
  apply sum_congr rfl
  intro v hv
  by_cases hu : IsUnit (v : ZMod q) <;> simp only [hu, ite_true, ite_false]

theorem unitShortMean_lifted (V : Finset ℕ) (β : ℕ → ℂ) (q Q c : ℕ) [NeZero q] [NeZero Q]
    (hqQ : q ∣ Q) (hc : c.Coprime q) :
    (Q.totient : ℂ)⁻¹ *
      (∑ u : (ZMod Q)ˣ, shortResidueProfile V β q
        ((c : ZMod q) * (ZMod.castHom hqQ (ZMod q)) (↑u⁻¹ : ZMod Q))) = unitShortMean V β q := by
  rw [unit_inverse_translate_lift_mean q Q c hqQ hc]
  exact (unitShortMean_eq_units_average V β q).symm

/-- Principal-character centering remains exact after lifting to every
genuine common unit modulus. -/
theorem unitCenteredShortProfile_lift_zero (V : Finset ℕ) (β : ℕ → ℂ)
    (q Q c : ℕ) [NeZero q] [NeZero Q] (hqQ : q ∣ Q) (hc : c.Coprime q) :
    (∑ u : (ZMod Q)ˣ, unitCenteredShortProfile V β q
      ((c : ZMod q) * (ZMod.castHom hqQ (ZMod q)) (↑u⁻¹ : ZMod Q))) = 0 := by
  classical
  have hzero : (∑ v : (ZMod q)ˣ, unitCenteredShortProfile V β q (v : ZMod q)) = 0 := by
    rw [← sum_zmod_eq_sum_units q _ (fun z hz ↦ by
      rw [unitCenteredShortProfile, ite_eq_right hz])]
    exact sum_unitCenteredShortProfile V β q
  have h := unit_inverse_translate_lift_mean q Q c hqQ hc (unitCenteredShortProfile V β q)
  rw [hzero, mul_zero] at h
  have hQ : (Q.totient : ℂ) ≠ 0 := by
    simpa only [ZMod.card_units_eq_totient] using
      (show (Fintype.card (ZMod Q)ˣ : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hQ)

end

end Erdos287.PairPrimeMoment
