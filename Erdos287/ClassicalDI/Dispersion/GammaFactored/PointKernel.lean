import Erdos287.ClassicalDI.Dispersion.GammaFactored.Convolution
import Erdos287.ClassicalDI.TypeI.Smoothing.Point

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  actualDensityLabels retainedAuxiliaryRoots SieveModel.markedCoefficients retainedLabelCarrier
  SieveModel.preCutoff

def rootPointKernel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (q aux m : ℕ) : ℂ := by
  classical
  exact if h : poissonLabelGood A e N 1 aux q then
    letI : NeZero q := ⟨(show 0 < q by simpa only [mul_one] using h.2.2.2.1).ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) * (modulus A * aux * q)
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A preCutoff e
      (Nat.pos_of_ne_zero h.1.ne_zero) (NeZero.pos q)).ne'⟩
    unitRootShortRow (retainedAuxiliaryRoots A e aux)
      (fun a => (retainedRootCoefficient A preCutoff e (SieveModel.markedCoefficients e N hN) aux a h.2.1 : ℂ))
      Q (fun a => canonicalPrimeResidue A preCutoff e aux q a h.2.1
        (by simpa only [mul_one, SieveModel.modulus] using h.2.2.2.2.1)) {1} (fun _ => 1) m
  else 0

theorem unitLabelPoint_eq_kernel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (short aux r m : ℕ) :
    unitLabelPoint A e N hN f short aux r m =
      squarefreeArithmeticFactor f r * rootPointKernel A e N hN (r * short) aux m := by
  classical
  have hgood : poissonLabelGood A e N 1 aux (r * short) ↔ poissonLabelGood A e N short aux r := by
    simp only [poissonLabelGood, mul_one]
  by_cases h : poissonLabelGood A e N short aux r
  · unfold unitLabelPoint rootPointKernel
    rw [dite_eq_left h, dite_eq_left (hgood.mpr h)]
    unfold unitRootShortRow retainedRootWFWeight
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    ring
  · simp only [unitLabelPoint, rootPointKernel, dite_eq_right h,
      dite_eq_right (fun hh => h (hgood.mp hh)), mul_zero]

theorem actualUnitLabelPoint_eq_kernel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (q aux m : ℕ) :
    TypeI.actualUnitLabelPoint A e N hN f q aux m =
      squarefreeArithmeticFactor f q * rootPointKernel A e N hN q aux m := by
  have hh := unitLabelPoint_eq_kernel A e N hN f 1 aux q m
  simpa only [unitLabelPoint, TypeI.actualUnitLabelPoint, TypeI.firstLabelModulus, mul_one] using hh

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
