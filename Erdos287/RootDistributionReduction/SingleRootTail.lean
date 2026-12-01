import Erdos287.RootDistributionReduction.SingleRootPoisson
import Erdos287.RootDistributionReduction.ProductRootPoisson

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

theorem fourier_nat_residue {q : ℕ} [NeZero q] (h : ℤ) (a : ℕ) :
    fourier h ((a : ℝ) / (q : ℝ) : UnitAddCircle) =
      ZMod.stdAddChar ((h : ZMod q) * (a : ZMod q)) := by
  have heq : ((h * (a : ℤ) : ℤ) : ZMod q) = (h : ZMod q) * (a : ZMod q) := by simp
  rw [← heq, ZMod.stdAddChar_coe, fourier_coe_apply]
  push_cast
  congr 1
  ring

theorem singleRootCutoffCount_eq_product (M : ℝ) (q c v : ℕ) :
    singleRootCutoffCount M q c v = productRootCutoffCount M q 1 c 0 v 1 := by
  classical
  unfold singleRootCutoffCount productRootCutoffCount
  apply tsum_congr
  intro u
  have hP : ((u : ZMod q) * (v : ZMod q) = (c : ZMod q) ∧
      (u : ZMod 1) * ((1 : ℕ) : ZMod 1) = ((0 : ℕ) : ZMod 1)) ↔
      (u : ZMod q) * (v : ZMod q) = (c : ZMod q) :=
    ⟨And.left, fun h ↦ ⟨h, Subsingleton.elim _ _⟩⟩
  simp only [hP]

theorem singleRootFrequency_eq_product (M : ℝ) (q c v : ℕ) [NeZero q] (h : ℤ) :
    singleRootFrequency M q c v h = productRootFrequency M q 1 c 0 v 1 h := by
  classical
  have hl : longInverseResidue 1 0 1 = 0 := by
    unfold longInverseResidue
    simp only [Nat.cast_zero, zero_mul, ZMod.val_zero]
  by_cases hv : v.Coprime q
  · have hvu := (ZMod.isUnit_iff_coprime v q).mpr hv
    rw [productRootFrequency, ite_eq_left ⟨hv, by decide⟩, doubleRootFrequency]
    simp only [hl, Nat.gcd_one_right, Nat.lcm_one_right]
    rw [dite_eq_left Nat.modEq_one]
    have hcomp : longInverseResidue q c v ≡ 0 [MOD Nat.gcd q 1] := by
      rw [Nat.gcd_one_right]
      exact Nat.modEq_one
    have hres := (mergedRootResidue_spec q 1 (longInverseResidue q c v) 0 hcomp).1
    have hcast : ((mergedRootResidue q 1 (longInverseResidue q c v) 0 hcomp : ℕ) : ZMod q) =
        (longInverseResidue q c v : ZMod q) := (ZMod.natCast_eq_natCast_iff _ _ q).mpr hres
    rw [fourier_nat_residue, hcast]
    simp only [singleRootFrequency, Kloosterman.reciprocalPhase, hvu, ite_true, longInverseResidue,
      ZMod.natCast_zmod_val, Int.cast_mul, Int.cast_natCast, Complex.real_smul, Complex.ofReal_div]
    have hchar : ZMod.stdAddChar ((h : ZMod q) * (c : ZMod q) * (v : ZMod q)⁻¹) =
        ZMod.stdAddChar ((h : ZMod q) * ((c : ZMod q) * (v : ZMod q)⁻¹)) := by congr 1; ring
    rw [hchar]
    ring
  · have hvu : ¬IsUnit (v : ZMod q) := fun h ↦ hv ((ZMod.isUnit_iff_coprime v q).mp h)
    have hnot : ¬(v.Coprime q ∧ Nat.Coprime 1 1) := fun h ↦ hv h.1
    simp only [productRootFrequency, ite_eq_right hnot, singleRootFrequency, Kloosterman.reciprocalPhase,
      hvu, ite_false, mul_zero]

attribute [local irreducible] sieveDimension M26

theorem singleRootCutoffCount_tail_M26 {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hM : 1 ≤ M) (hMN : M ≤ N) (q c v : ℕ) [NeZero q] (hc : c.Coprime q) :
    ‖singleRootCutoffCount M q c v -
      (∑ h ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q 1⌋₊,
        singleRootFrequency M q c v h)‖ ≤ N ^ (-90 : ℝ) := by
  rw [singleRootCutoffCount_eq_product]
  simp_rw [singleRootFrequency_eq_product]
  exact productRootCutoffCount_tail_M26 hN hM hMN q 1 c 0 v 1 hc (by simp)

end

end Erdos287.PairPrimeMoment
