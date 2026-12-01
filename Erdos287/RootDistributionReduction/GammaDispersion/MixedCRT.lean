import Erdos287.RootDistributionReduction.GammaDispersion.MixedMoebius
import Erdos287.RootDistributionReduction.GammaDispersion.PeriodLift

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap

attribute [local instance] lcmNeZero

def mixedDivisorClass (q c m d : ℕ) [NeZero q] (hqd : q.Coprime d) : ℕ :=
  mergedRootResidue q d (longInverseResidue q c m) 0 (by rw [hqd.gcd_eq_one]; exact Nat.modEq_one)

theorem mixedDivisorIndicator_crt (q c m d u : ℕ) [NeZero q]
    (hc : c.Coprime q) (hm : m.Coprime q) (hqd : q.Coprime d) :
    (if d ∣ u then productResidueCount q c m u else 0) =
      if (u : ℤ) ≡ (mixedDivisorClass q c m d hqd : ℤ) [ZMOD q * d] then (1 : ℂ) else 0 := by
  have hp : ((u : ZMod q) * (m : ZMod q) = (c : ZMod q)) ↔
      (u : ℤ) ≡ (longInverseResidue q c m : ℤ) [ZMOD q] := by
    have hh := int_product_long_residue q c m hc (u : ℤ)
    simp only [Int.cast_natCast] at hh
    exact hh.trans (and_iff_right hm)
  have hd : d ∣ u ↔ (u : ℤ) ≡ 0 [ZMOD d] := by
    constructor
    · intro h
      exact Int.natCast_modEq_iff.mpr (Nat.modEq_zero_iff_dvd.mpr h)
    · intro h
      exact Nat.modEq_zero_iff_dvd.mp (Int.natCast_modEq_iff.mp h)
  have hcomp : longInverseResidue q c m ≡ 0 [MOD Nat.gcd q d] := by
    rw [hqd.gcd_eq_one]
    exact Nat.modEq_one
  have hh := double_root_indicator q d (longInverseResidue q c m) 0 (u : ℤ) (1 : ℂ)
  simp only [dite_eq_left hcomp, hqd.lcm_eq_mul] at hh
  apply Eq.trans _ hh
  unfold productResidueCount
  simp_rw [hp, hd]
  split_ifs <;> simp_all

theorem mixedDivisorResidue_zero_of_not_coprime (q₁ q₂ c₁ m d : ℕ) [NeZero q₁] [NeZero q₂]
    (hc : c₁.Coprime q₁) (hdq : ¬ d.Coprime q₁) (z : ZMod (Nat.lcm q₁ q₂)) :
    mixedDivisorResidue q₁ q₂ c₁ m d z = 0 := by
  unfold mixedDivisorResidue productResidueCount
  split_ifs with hdu hroot
  · have hu : z.val.Coprime q₁ := by
      apply (ZMod.isUnit_iff_coprime _ _).mp
      exact isUnit_of_mul_isUnit_left (hroot.symm ▸ (ZMod.isUnit_iff_coprime c₁ q₁).mpr hc)
    exact (hdq (Nat.Coprime.of_dvd_left hdu hu)).elim
  all_goals rfl

theorem mixedDivisorNonzero_eq_progression (ψ : 𝓢(ℝ, ℂ)) (Y q₁ q₂ c₁ m d : ℕ)
    [NeZero q₁] [NeZero q₂] (hd : d ∣ q₂) (hc : c₁.Coprime q₁)
    (hm : m.Coprime q₁) (hqd : q₁.Coprime d)
    (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0) :
    periodicSchwartzNonzero ψ (Nat.lcm q₁ q₂) (mixedDivisorResidue q₁ q₂ c₁ m d) =
      Poisson.progression ψ (q₁ * d) (mixedDivisorClass q₁ c₁ m d hqd) -
        (q₁ * d : ℂ)⁻¹ * (∫ x : ℝ, ψ x) := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos q₂)
  letI : NeZero (q₁ * d) := ⟨(Nat.mul_pos (NeZero.pos q₁) hdpos).ne'⟩
  have hQL : q₁ * d ∣ Nat.lcm q₁ q₂ := hqd.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_lcm_left q₁ q₂) (hd.trans (Nat.dvd_lcm_right q₁ q₂))
  have he : mixedDivisorResidue q₁ q₂ c₁ m d =
      (fun z ↦ if (ZMod.castHom hQL (ZMod (q₁ * d))) z =
        (mixedDivisorClass q₁ c₁ m d hqd : ZMod (q₁ * d)) then 1 else 0) := by
    funext z
    rw [mixedDivisorResidue, mixedDivisorIndicator_crt q₁ c₁ m d z.val hc hm hqd]
    have hz : (z.val : ZMod (q₁ * d)) = (ZMod.castHom hQL (ZMod (q₁ * d))) z := by
      simpa only [map_natCast] using congrArg (ZMod.castHom hQL (ZMod (q₁ * d))) (ZMod.natCast_zmod_val z)
    simp only [← Nat.cast_mul, Int.natCast_modEq_iff, ← ZMod.natCast_eq_natCast_iff, hz]
  rw [he]
  calc
    _ = periodicSchwartzNonzero ψ (q₁ * d)
        (fun z ↦ if z = (mixedDivisorClass q₁ c₁ m d hqd : ZMod (q₁ * d)) then 1 else 0) :=
      periodicSchwartzNonzero_lift ψ Y (q₁ * d) (Nat.lcm q₁ q₂) hQL
        (fun z ↦ if z = (mixedDivisorClass q₁ c₁ m d hqd : ZMod (q₁ * d)) then 1 else 0) hψ
    _ = _ := by
      simpa only [Nat.cast_mul] using
        periodicSchwartzNonzero_singleton ψ Y (q₁ * d) (mixedDivisorClass q₁ c₁ m d hqd) hψ

end

end Erdos287.PairPrimeMoment
