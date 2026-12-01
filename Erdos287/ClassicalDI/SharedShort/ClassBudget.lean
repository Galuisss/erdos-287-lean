import Erdos287.ClassicalDI.Dispersion.SharedSource
import Erdos287.ClassicalDI.SharedShort.NativeFamilyBound

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment Payment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def actualClassSmoothedMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (mainBlock S V Kt ell : ℕ)
    (Qs Ns Hs : Finset ℕ) (dL dR : ℕ) (beta : ℕ → ℕ → ℕ → ℕ → ℂ)
    (mellin phaseLeft phaseRight : ℝ) (frequency : ℤ) (Y : ℕ) (G : ℝ) (cl : SharedShortLabelClass) : ℝ :=
  let R := (2 : ℝ) ^ mainBlock / S
  let D := R / (2 * cl.mainLeft)
  let C := (R / (2 * cl.mainRight)) * V
  let delta := A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap
  ‖sharedShortFrozenSmoothedFamily D C delta cl G Qs (sharedShortUniformProductLevels V) Kt ell Ns Hs
    (sharedShortUniformFrequencies frequency Kt V Y) dL dR beta mellin phaseLeft phaseRight frequency‖ +
  ‖sharedShortFrozenSmoothedFamily D (2 * C) delta cl G Qs (sharedShortUniformProductLevels V) Kt ell Ns Hs
    (sharedShortUniformFrequencies frequency Kt V Y) dL dR beta mellin phaseLeft phaseRight frequency‖

/-- The two physical rectangles of an actual new-template label class. -/
theorem actual_class_mass_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {x : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (g : SharedShortFrozenFamilyData x)
    (mainBlock S : ℕ)
    (hF : g.F = A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)))
    (hR : g.R = (2 : ℝ) ^ mainBlock / S) :
    actualClassSmoothedMass A e mainBlock S g.V g.Kt g.ℓ
      g.Qs g.Ns g.Hs g.dL g.dR g.β g.τ g.x g.y g.a g.Y (overlapCutoff x) g.cl ≤
      2 * Threshold.spectralConstant * x ^ nativePowerLoss * typeIISource g.Q g.R g.V g.Kt g.Y := by
  have hh := add_le_add (native_family_source_bound hx g false) (native_family_source_bound hx g true)
  have hclasses : actualClassSmoothedMass A e mainBlock S g.V g.Kt g.ℓ
      g.Qs g.Ns g.Hs g.dL g.dR g.β g.τ g.x g.y g.a g.Y (overlapCutoff x) g.cl =
      ‖(geometricFrozenFamily hx g).family g.D (g.C false) (overlapCutoff x)‖ +
      ‖(geometricFrozenFamily hx g).family g.D (g.C true) (overlapCutoff x)‖ := by
    rw [geometric_family_eq hx g, geometric_family_eq hx g]
    simp only [actualClassSmoothedMass, SharedShortFrozenFamilyData.D, SharedShortFrozenFamilyData.C,
      SharedShortFrozenFamilyData.K, SharedShortFrozenFamilyData.W, hR, hF,
      Bool.false_eq_true, ite_false, ite_true, one_mul, mul_assoc]

  rw [hclasses]
  exact hh.trans_eq (by ring)

end
end Erdos287.ClassicalDI.SharedShort
