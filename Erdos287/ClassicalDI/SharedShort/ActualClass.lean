import Erdos287.ClassicalDI.SharedShort.ClassBudget

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment Payment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- Scalar support and coefficient geometry for one actual label class. -/
structure ActualClassGeometry {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (x : ℝ) (mainBlock S Q V Y Kt ell : ℕ)
    (Qs Ns Hs : Finset ℕ) (dL dR : ℕ) (beta : ℕ → ℕ → ℕ → ℕ → ℂ)
    (mellin phaseLeft phaseRight : ℝ) (frequency : ℤ) (cl : SharedShortLabelClass) where
  data : SharedShortFrozenFamilyData x
  F_eq : data.F = A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0))
  cl_eq : data.cl = cl
  dL_eq : data.dL = dL
  dR_eq : data.dR = dR
  ell_eq : data.ℓ = ell
  Q_eq : data.Q = Q
  V_eq : data.V = V
  Y_eq : data.Y = Y
  Kt_eq : data.Kt = Kt
  S_eq : data.S = S
  R_eq : data.R = (2 : ℝ) ^ mainBlock / S
  Qs_eq : data.Qs = Qs
  Ns_eq : data.Ns = Ns
  Hs_eq : data.Hs = Hs
  beta_eq : data.β = beta
  mellin_eq : data.τ = mellin
  phaseLeft_eq : data.x = phaseLeft
  phaseRight_eq : data.y = phaseRight
  frequency_eq : data.a = frequency

namespace ActualClassGeometry
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {x : ℝ} {mainBlock S Q V Y Kt ell : ℕ}
  {Qs Ns Hs : Finset ℕ} {dL dR : ℕ} {beta : ℕ → ℕ → ℕ → ℕ → ℂ}
  {mellin phaseLeft phaseRight : ℝ} {frequency : ℤ} {cl : SharedShortLabelClass}
  (c : ActualClassGeometry A e x mainBlock S Q V Y Kt ell Qs Ns Hs dL dR beta
    mellin phaseLeft phaseRight frequency cl)

include c

def withTest (beta' : ℕ → ℕ → ℕ → ℕ → ℂ)
    (hbeta' : ∀ q₁ q₂ t n, ‖beta' q₁ q₂ t n‖ ≤ x ^ IntervalMean.v)
    (mellin' phaseLeft' phaseRight' : ℝ) :
    ActualClassGeometry A e x mainBlock S Q V Y Kt ell Qs Ns Hs dL dR beta'
      mellin' phaseLeft' phaseRight' frequency cl :=
  { data := { c.data with
      β := beta'
      β_bound := fun q₁ _ q₂ _ t _ n _ => hbeta' q₁ q₂ t n
      τ := mellin'
      x := phaseLeft'
      y := phaseRight' }
    F_eq := c.F_eq, cl_eq := c.cl_eq, dL_eq := c.dL_eq, dR_eq := c.dR_eq
    ell_eq := c.ell_eq, Q_eq := c.Q_eq, V_eq := c.V_eq, Y_eq := c.Y_eq
    Kt_eq := c.Kt_eq, S_eq := c.S_eq, R_eq := c.R_eq
    Qs_eq := c.Qs_eq, Ns_eq := c.Ns_eq, Hs_eq := c.Hs_eq
    beta_eq := rfl, mellin_eq := rfl, phaseLeft_eq := rfl, phaseRight_eq := rfl
    frequency_eq := c.frequency_eq }

theorem mass_bound (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    actualClassSmoothedMass A e mainBlock S V Kt ell Qs Ns Hs dL dR
      beta mellin phaseLeft phaseRight frequency Y (overlapCutoff x) cl ≤
      2 * Threshold.spectralConstant * x ^ nativePowerLoss *
        typeIISource Q ((2 : ℝ) ^ mainBlock / S) V Kt Y := by
  have hh := actual_class_mass_bound A e hx c.data mainBlock S c.F_eq c.R_eq
  simpa only [c.cl_eq, c.dL_eq, c.dR_eq, c.ell_eq, c.Q_eq, c.V_eq, c.Y_eq,
    c.Kt_eq, c.R_eq, c.Qs_eq, c.Ns_eq, c.Hs_eq, c.beta_eq, c.mellin_eq,
    c.phaseLeft_eq, c.phaseRight_eq, c.frequency_eq] using hh

theorem overlap_small : (cl.overlap : ℝ) ≤ x ^ IntervalMean.v := by
  rw [← c.cl_eq]
  exact c.data.overlap_small

end ActualClassGeometry
end
end Erdos287.ClassicalDI.SharedShort
