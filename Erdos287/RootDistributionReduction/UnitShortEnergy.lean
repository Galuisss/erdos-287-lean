import Erdos287.RootDistributionReduction.FiniteMeanEnergy
import Erdos287.RootDistributionReduction.ShortFourierEnergy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def unitResidues (q : ℕ) [NeZero q] : Finset (ZMod q) := by
  classical
  exact univ.filter IsUnit

theorem unitResidues_nonempty (q : ℕ) [NeZero q] : (unitResidues q).Nonempty := by
  classical
  exact ⟨1, mem_filter.mpr ⟨mem_univ _, isUnit_one⟩⟩

theorem unitResidues_card (q : ℕ) [NeZero q] : (unitResidues q).card = q.totient := by
  classical
  have he : unitResidues q = (univ : Finset ((ZMod q)ˣ)).image (fun (u : (ZMod q)ˣ) ↦ (u : ZMod q)) := by
    ext x
    simp only [unitResidues, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact u.isUnit
  rw [he, card_image_of_injective _ Units.val_injective, card_univ, ZMod.card_units_eq_totient]

theorem sum_unit_shortResidueProfile (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) [NeZero q] :
    (∑ x ∈ unitResidues q, shortResidueProfile V β q x) =
      ∑ v ∈ V, if IsUnit (v : ZMod q) then β v else 0 := by
  classical
  unfold shortResidueProfile
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  simp [unitResidues]

def unitShortMean (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) : ℂ := by
  classical
  exact (q.totient : ℂ)⁻¹ * ∑ v ∈ V, if IsUnit (v : ZMod q) then β v else 0

theorem unitShortMean_eq_finiteMean (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) [NeZero q] :
    unitShortMean V β q = finiteComplexMean (unitResidues q) (shortResidueProfile V β q) := by
  classical
  rw [finiteComplexMean, unitResidues_card, sum_unit_shortResidueProfile]
  unfold unitShortMean
  congr 1
  apply sum_congr rfl
  intro v hv
  by_cases hu : IsUnit (v : ZMod q) <;> simp only [hu, ite_true, ite_false]

def unitCenteredShortProfile (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) (x : ZMod q) : ℂ := by
  classical
  exact if IsUnit x then shortResidueProfile V β q x - unitShortMean V β q else 0

def unitShortFourierCoefficient (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) [NeZero q] (m : ZMod q) : ℂ :=
  ZMod.dft (unitCenteredShortProfile V β q) m

/-- Both restriction to the unit classes and removal of the actual
principal-character mean decrease the true short-column energy. -/
theorem unitCenteredShortProfile_energy_le (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) [NeZero q] :
    (∑ x : ZMod q, ‖unitCenteredShortProfile V β q x‖ ^ (2 : ℕ)) ≤
      ∑ x : ZMod q, ‖shortResidueProfile V β q x‖ ^ (2 : ℕ) := by
  classical
  have he : (∑ x : ZMod q, ‖unitCenteredShortProfile V β q x‖ ^ (2 : ℕ)) =
      ∑ x ∈ unitResidues q, ‖shortResidueProfile V β q x - unitShortMean V β q‖ ^ (2 : ℕ) := by
    rw [unitResidues, sum_filter]
    apply sum_congr rfl
    intro x hx
    by_cases hu : IsUnit x <;> simp only [unitCenteredShortProfile, hu, ite_true, ite_false, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [he, unitShortMean_eq_finiteMean]
  exact (finite_centered_energy_le (unitResidues q) (shortResidueProfile V β q) (unitResidues_nonempty q)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _))

theorem unitShortFourier_energy_le (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) [NeZero q] :
    (∑ m : ZMod q, ‖unitShortFourierCoefficient V β q m‖ ^ (2 : ℕ)) ≤
      ∑ m : ZMod q, ‖shortFourierCoefficient V β q m‖ ^ (2 : ℕ) := by
  rw [shortFourierCoefficient_parseval]
  exact (dft_parseval q (unitCenteredShortProfile V β q)).le.trans
    (mul_le_mul_of_nonneg_left (unitCenteredShortProfile_energy_le V β q) (Nat.cast_nonneg _))

theorem unitShortFourier_energy_le_of_lt (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) [NeZero q]
    (hV : ∀ v ∈ V, v < q) :
    (∑ m : ZMod q, ‖unitShortFourierCoefficient V β q m‖ ^ (2 : ℕ)) ≤
      (q : ℝ) * ∑ v ∈ V, ‖β v‖ ^ (2 : ℕ) :=
  (unitShortFourier_energy_le V β q).trans_eq (shortFourierCoefficient_parseval_of_lt V β q hV)

theorem unitShortFourier_l1_sq_le_of_lt (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) [NeZero q]
    (hV : ∀ v ∈ V, v < q) :
    (∑ m : ZMod q, ‖unitShortFourierCoefficient V β q m‖) ^ (2 : ℕ) ≤
      (q : ℝ) ^ (2 : ℕ) * ∑ v ∈ V, ‖β v‖ ^ (2 : ℕ) := by
  have hcs := sum_mul_sq_le_sq_mul_sq (s := (univ : Finset (ZMod q)))
    (fun _ ↦ (1 : ℝ)) (fun m ↦ ‖unitShortFourierCoefficient V β q m‖)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, ZMod.card, mul_one] at hcs
  have hh := mul_le_mul_of_nonneg_left (unitShortFourier_energy_le_of_lt V β q hV) (show (0 : ℝ) ≤ q from Nat.cast_nonneg q)
  exact hcs.trans (hh.trans_eq (by ring))

end

end Erdos287.PairPrimeMoment
