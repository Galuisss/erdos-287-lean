import Erdos287.RootDistributionReduction.ModerateTypeI.LongPoisson

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def unitRamanujanPhase (q : ℕ) [NeZero q] (h : ℤ) : ℂ :=
  ∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((h : ZMod q) * (u : ZMod q))

theorem unitSingleCompletedRoot_singleton (q c v : ℕ) [NeZero q] (hc : c.Coprime q) (h : ℤ) :
    unitSingleCompletedRoot q c {v} (fun _ ↦ 1) h =
      Kloosterman.reciprocalPhase q (h * (c : ℤ)) (v : ZMod q) -
        (q.totient : ℂ)⁻¹ * unitRamanujanPhase q h * (if IsUnit (v : ZMod q) then 1 else 0) := by
  classical
  let C := ZMod.unitOfCoprime c hc
  have hC : IsUnit (c : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hc
  have hprofile (u : (ZMod q)ˣ) :
      unitCenteredShortProfile {v} (fun _ ↦ 1) q ((c : ZMod q) * (↑u⁻¹ : ZMod q)) =
        (if (c : ZMod q) * (↑u⁻¹ : ZMod q) = (v : ZMod q) then (1 : ℂ) else 0) -
          (q.totient : ℂ)⁻¹ * (if IsUnit (v : ZMod q) then 1 else 0) := by
    rw [unitCenteredShortProfile, ite_eq_left (hC.mul u⁻¹.isUnit)]
    simp only [shortResidueProfile, unitShortMean, sum_singleton]
  rw [unitSingleCompletedRoot]
  simp_rw [hprofile, mul_sub]
  rw [sum_sub_distrib]
  have hmean : (∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((h : ZMod q) * (u : ZMod q)) *
      ((q.totient : ℂ)⁻¹ * (if IsUnit (v : ZMod q) then 1 else 0))) =
      (q.totient : ℂ)⁻¹ * unitRamanujanPhase q h * (if IsUnit (v : ZMod q) then 1 else 0) := by
    simp only [unitRamanujanPhase, mul_sum, sum_mul]
    apply sum_congr rfl
    intro u hu
    ring
  rw [hmean]
  congr 1
  by_cases hv : IsUnit (v : ZMod q)
  · have hv' := hv
    obtain ⟨V, hV⟩ := hv
    let U : (ZMod q)ˣ := C * V⁻¹
    have hcond (u : (ZMod q)ˣ) :
        (c : ZMod q) * (↑u⁻¹ : ZMod q) = (v : ZMod q) ↔ u = U := by
      have he : (c : ZMod q) * (↑u⁻¹ : ZMod q) = (v : ZMod q) ↔ C * u⁻¹ = V := by
        rw [← hV]
        change (↑(C * u⁻¹) : ZMod q) = ↑V ↔ C * u⁻¹ = V
        exact ⟨fun h ↦ Units.ext h, fun h ↦ congrArg Units.val h⟩
      rw [he]
      dsimp only [U]
      simp only [mul_inv_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq]
      rw [mul_comm V u]
      exact eq_comm
    simp_rw [hcond]
    rw [sum_eq_single U]
    · simp only [ite_true, mul_one]
      rw [Kloosterman.reciprocalPhase, ite_eq_left hv']
      simp only [U, C, Units.val_mul, ZMod.coe_unitOfCoprime, Int.cast_mul, Int.cast_natCast,
        ← hV, ZMod.inv_coe_unit]
      congr 1
      ring
    · intro u hu hne
      rw [ite_eq_right hne, mul_zero]
    · simp
  · rw [Kloosterman.reciprocalPhase, ite_eq_right hv]
    apply sum_eq_zero
    intro u hu
    have hne : (c : ZMod q) * (↑u⁻¹ : ZMod q) ≠ (v : ZMod q) := by
      intro he
      exact hv (he ▸ hC.mul u⁻¹.isUnit)
    rw [ite_eq_right hne, mul_zero]

end

end Erdos287.PairPrimeMoment
