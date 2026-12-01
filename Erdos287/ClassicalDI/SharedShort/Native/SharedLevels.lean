import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveCRT.NatPeriod
import Erdos287.RootDistributionReduction.UnitAuxiliarySlice.DensityData
import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualZeroLabelBudget

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical

theorem sharedComposite_period (F s a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Nat.lcm (F * a * s) (F * b * s) =
      F * s * Nat.gcd a b * (a / Nat.gcd a b) * (b / Nat.gcd a b) := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have hgb : g ∣ b := Nat.gcd_dvd_right _ _
  have hab : (a / g).Coprime (b / g) := Nat.coprime_div_gcd_div_gcd hg
  calc
    _ = Nat.lcm ((F * s * g) * (a / g)) ((F * s * g) * (b / g)) := by
      congr 1
      · rw [mul_assoc _ g, Nat.mul_div_cancel' hga]; ring
      · rw [mul_assoc _ g, Nat.mul_div_cancel' hgb]; ring
    _ = (F * s * g) * Nat.lcm (a / g) (b / g) := Nat.lcm_mul_left _ _ _
    _ = _ := by rw [hab.lcm_eq_mul]; ring

theorem coprimeProduct_div_common (a r g : ℕ) (har : a.Coprime r)
    (hg : 0 < g) (hgar : g ∣ a * r) :
    (a * r) / g = (a / Nat.gcd g a) * (r / Nat.gcd g r) := by
  have he := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime har).mpr hgar
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [Nat.mul_div_cancel' hgar]
  calc
    _ = (Nat.gcd g a * (a / Nat.gcd g a)) * (Nat.gcd g r * (r / Nat.gcd g r)) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right g a), Nat.mul_div_cancel' (Nat.gcd_dvd_right g r)]
    _ = (Nat.gcd g a * Nat.gcd g r) * (a / Nat.gcd g a) * (r / Nat.gcd g r) := by ring
    _ = g * (a / Nat.gcd g a) * (r / Nat.gcd g r) :=
      congrArg (fun x : ℕ ↦ x * (a / Nat.gcd g a) * (r / Nat.gcd g r)) he
    _ = _ := by ring

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualSharedComposite (i : Dispersion.ActualDensityRoot A e N S T short) : ℕ := i.1.val.1 * i.1.val.2

def actualSharedOverlap (i z : Dispersion.ActualDensityRoot A e N S T short) : ℕ :=
  Nat.gcd (actualSharedComposite i) (actualSharedComposite z)

def actualSharedPrimitive (i z : Dispersion.ActualDensityRoot A e N S T short) : ℕ :=
  actualSharedComposite i / actualSharedOverlap i z

theorem actualSharedComposite_pos (i : Dispersion.ActualDensityRoot A e N S T short) :
    0 < actualSharedComposite i :=
  Nat.mul_pos (Nat.pos_of_ne_zero (Dispersion.actualDensityLabel_good i.1).1.ne_zero)
    (Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good i.1).2.2.2.1)

theorem actualSharedPair_period (i z : Dispersion.ActualDensityRoot A e N S T short) :
    Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) =
      Dispersion.zeroModeFixedModulus A (e (.inl 0)) * short * actualSharedOverlap i z *
        actualSharedPrimitive i z * actualSharedPrimitive z i := by
  have hfactor (x : Dispersion.ActualDensityRoot A e N S T short) :
      Dispersion.actualDensityModulus x = Dispersion.zeroModeFixedModulus A (e (.inl 0)) * actualSharedComposite x * short := by
    simp only [Dispersion.actualDensityModulus, Dispersion.zeroModeFixedModulus, actualSharedComposite, mul_assoc]
  rw [hfactor i, hfactor z]
  simpa only [actualSharedOverlap, actualSharedPrimitive, Nat.gcd_comm (actualSharedComposite z)] using
    sharedComposite_period (Dispersion.zeroModeFixedModulus A (e (.inl 0))) short
      (actualSharedComposite i) (actualSharedComposite z) (actualSharedComposite_pos i) (actualSharedComposite_pos z)

theorem actualSharedPrimitive_aux_long (i z : Dispersion.ActualDensityRoot A e N S T short) :
    actualSharedPrimitive i z =
      (i.1.val.1 / Nat.gcd (actualSharedOverlap i z) i.1.val.1) *
        (i.1.val.2 / Nat.gcd (actualSharedOverlap i z) i.1.val.2) := by
  have har : i.1.val.1.Coprime i.1.val.2 :=
    ((Dispersion.actualDensityLabel_good i.1).2.2.2.2.1.of_dvd_left (dvd_mul_right i.1.val.2 short)
      |>.of_dvd_right (dvd_mul_left i.1.val.1 _)).symm
  exact coprimeProduct_div_common _ _ _ har
    (Nat.gcd_pos_of_pos_left _ (actualSharedComposite_pos i)) (Nat.gcd_dvd_left _ _)

end

end Erdos287.ClassicalDI.SharedShort.Native
