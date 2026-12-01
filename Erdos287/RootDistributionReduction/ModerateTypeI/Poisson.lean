import Erdos287.RootDistributionReduction.ModerateTypeI.Kernel
import Erdos287.RootDistributionReduction.UnitPairPoisson

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

def unitSingleResidueWeight (q c : ℕ) [NeZero q] (V : Finset ℕ)
    (β : ℕ → ℂ) (z : ZMod q) : ℂ := unitShortColumn V β q c z.val

def unitSingleCompletedRoot (q c : ℕ) [NeZero q] (V : Finset ℕ)
    (β : ℕ → ℂ) (h : ℤ) : ℂ :=
  ∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((h : ZMod q) * (u : ZMod q)) *
    unitCenteredShortProfile V β q ((c : ZMod q) * (↑u⁻¹ : ZMod q))

theorem unitSingleResidueWeight_phase (q c : ℕ) [NeZero q] (hc : c.Coprime q)
    (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) :
    (∑ z : ZMod q, ZMod.stdAddChar ((h : ZMod q) * z) *
      unitSingleResidueWeight q c V β z) = unitSingleCompletedRoot q c V β h := by
  rw [sum_zmod_eq_sum_units]
  · unfold unitSingleCompletedRoot unitSingleResidueWeight
    apply sum_congr (by ext u; simp)
    intro u hu
    rw [unitShortColumn_eq_profile _ _ _ _ _ hc, ZMod.natCast_zmod_val,
      ite_eq_left u.isUnit, ZMod.inv_coe_unit]
  · intro z hz
    rw [unitSingleResidueWeight, unitShortColumn_eq_profile _ _ _ _ _ hc,
      ZMod.natCast_zmod_val, ite_eq_right hz, mul_zero]

/-- One-column completion keeps the original centered short Fourier coefficient. -/
theorem unitSingleCompletedRoot_eq_kloosterman (q c : ℕ) [NeZero q]
    (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) :
    unitSingleCompletedRoot q c V β h =
      (q : ℂ)⁻¹ * ∑ m : ZMod q, unitShortFourierCoefficient V β q m *
        Kloosterman.sum q (h : ZMod q) (m * (c : ZMod q)) := by
  classical
  unfold unitSingleCompletedRoot
  simp_rw [unitCenteredShortProfile_fourier]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  rw [Kloosterman.sum]
  simp only [mul_sum]
  apply sum_congr (by ext u; simp)
  intro u hu
  rw [AddChar.map_add_eq_mul]
  have he : m * ((c : ZMod q) * (↑u⁻¹ : ZMod q)) =
      m * (c : ZMod q) * (↑u⁻¹ : ZMod q) := by ring
  rw [he]
  ring

theorem unitSingleCompletedRoot_eq_nonzero_kloosterman (q c : ℕ) [NeZero q]
    (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) :
    unitSingleCompletedRoot q c V β h =
      (q : ℂ)⁻¹ * ∑ m ∈ (univ : Finset (ZMod q)).erase 0,
        unitShortFourierCoefficient V β q m *
          Kloosterman.sum q (h : ZMod q) (m * (c : ZMod q)) := by
  rw [unitSingleCompletedRoot_eq_kloosterman]
  congr 1
  exact sum_erase_zero_of_zero _ (by rw [unitShortFourierCoefficient_zero, zero_mul])

def unitSingleCutoffCount (M : ℝ) (q c : ℕ) [NeZero q] (V : Finset ℕ)
    (β : ℕ → ℂ) : ℂ :=
  ∑ u ∈ Icc 0 ⌈5 * M⌉₊, DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) *
    unitShortColumn V β q c u

def unitSingleRootFrequency (M : ℝ) (q c : ℕ) [NeZero q]
    (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) : ℂ :=
  (M / (q : ℝ) : ℂ) *
    (𝓕 (DICutoff.schwartzPhi DICutoff.order)) ((M / (q : ℝ)) * h) *
      unitSingleCompletedRoot q c V β h

theorem unitSingleCutoffCount_poisson {M : ℝ} (hM : 0 < M)
    (q c : ℕ) [NeZero q] (hc : c.Coprime q) (V : Finset ℕ) (β : ℕ → ℂ) :
    unitSingleCutoffCount M q c V β = ∑' h : ℤ, unitSingleRootFrequency M q c V β h := by
  have he : unitSingleCutoffCount M q c V β =
      periodicCutoffCount M q (unitSingleResidueWeight q c V β) := by
    unfold unitSingleCutoffCount periodicCutoffCount unitSingleResidueWeight
    apply sum_congr rfl
    intro u hu
    rw [unitShortColumn_congr _ _ q c _ u (ZMod.natCast_zmod_val _)]
  rw [he, periodicCutoffCount_poisson hM]
  apply tsum_congr
  intro h
  rw [periodicCutoffFrequency, unitSingleResidueWeight_phase q c hc]
  rfl

end

end Erdos287.PairPrimeMoment
