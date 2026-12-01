import Erdos287.RootDistributionReduction.UnitShortEnergy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem shortResidueProfile_star (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) (x : ZMod q) :
    shortResidueProfile V (fun v ↦ star (β v)) q x = star (shortResidueProfile V β q x) := by
  classical
  unfold shortResidueProfile
  rw [star_sum]
  apply sum_congr rfl
  intro v hv
  by_cases he : x = (v : ZMod q) <;> simp only [he, ite_true, ite_false, star_zero]

theorem unitShortMean_star (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) :
    unitShortMean V (fun v ↦ star (β v)) q = star (unitShortMean V β q) := by
  classical
  unfold unitShortMean
  have hs : (∑ v ∈ V, if IsUnit (v : ZMod q) then star (β v) else 0) =
      star (∑ v ∈ V, if IsUnit (v : ZMod q) then β v else 0) := by
    rw [star_sum]
    apply sum_congr rfl
    intro v hv
    by_cases hu : IsUnit (v : ZMod q) <;> simp only [hu, ite_true, ite_false, star_zero]
  rw [hs]
  simp [Complex.star_def, mul_comm]

theorem unitCenteredShortProfile_star (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) (x : ZMod q) :
    unitCenteredShortProfile V (fun v ↦ star (β v)) q x = star (unitCenteredShortProfile V β q x) := by
  classical
  unfold unitCenteredShortProfile
  by_cases hu : IsUnit x
  · simp only [hu, ite_true, shortResidueProfile_star, unitShortMean_star, star_sub]
  · simp only [hu, ite_false, star_zero]

theorem unitShortFourierCoefficient_star (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) [NeZero q] (m : ZMod q) :
    unitShortFourierCoefficient V (fun v ↦ star (β v)) q m =
      star (unitShortFourierCoefficient V β q (-m)) := by
  have he : unitCenteredShortProfile V (fun v ↦ star (β v)) q =
      fun x ↦ star (unitCenteredShortProfile V β q x) := funext (unitCenteredShortProfile_star V β q)
  rw [unitShortFourierCoefficient, he, dft_star]
  rfl

theorem sum_unitCenteredShortProfile (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) [NeZero q] :
    (∑ x : ZMod q, unitCenteredShortProfile V β q x) = 0 := by
  classical
  have he : (∑ x : ZMod q, unitCenteredShortProfile V β q x) =
      ∑ x ∈ unitResidues q, (shortResidueProfile V β q x - unitShortMean V β q) := by
    rw [unitResidues, sum_filter]
    apply sum_congr rfl
    intro x hx
    by_cases hu : IsUnit x <;> simp only [unitCenteredShortProfile, hu, ite_true, ite_false]
  rw [he, sum_sub_distrib, sum_const, nsmul_eq_mul, unitResidues_card]
  have hmean := sum_eq_card_smul_mean (unitResidues q) (shortResidueProfile V β q) (unitResidues_nonempty q)
  rw [← unitShortMean_eq_finiteMean, unitResidues_card, Complex.real_smul, Complex.ofReal_natCast] at hmean
  rw [hmean, sub_self]

theorem unitShortFourierCoefficient_zero (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) [NeZero q] :
    unitShortFourierCoefficient V β q 0 = 0 := by
  unfold unitShortFourierCoefficient
  simp only [ZMod.dft_apply, mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]
  exact sum_unitCenteredShortProfile V β q

theorem unitCenteredShortProfile_fourier (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) [NeZero q] (x : ZMod q) :
    unitCenteredShortProfile V β q x = (q : ℂ)⁻¹ * ∑ m : ZMod q,
      ZMod.stdAddChar (m * x) * unitShortFourierCoefficient V β q m := by
  have h := congrFun (ZMod.dft.symm_apply_apply (unitCenteredShortProfile V β q)) x
  simpa only [ZMod.invDFT_apply, smul_eq_mul, unitShortFourierCoefficient] using h.symm

end

end Erdos287.PairPrimeMoment
