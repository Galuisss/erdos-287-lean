import Erdos287.KuznetsovRadial.OperatorWronskian
import Erdos287.KuznetsovRadial.CauchyProfile

noncomputable section

open Set Filter
open scoped Topology

namespace Erdos287.KuznetsovRadial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma cfcHom_commute_profiles (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (f g : C(spectrum ℝ M, ℝ)) : Commute (cfcHom (R := ℝ) hM f) (cfcHom (R := ℝ) hM g) := by
  rw [commute_iff_eq, ← map_mul, ← map_mul, mul_comm]

omit [CompleteSpace H] in
/-- Concrete two-Cauchy-data reconstruction in the actual Hilbert space. -/
lemma reconstruct_cauchy_data (J F G : H →L[ℂ] H)
    (hJF : Commute J F) (hJG : Commute J G) (hFG : Commute F G)
    (hinv : J * (F * F + G * G) = 1) (u v : H) (hW : F v = G u) :
    F (J (F u + G v)) = u ∧ G (J (F u + G v)) = v := by
  have hFJ (w : H) : F (J w) = J (F w) :=
    congrArg (fun S : H →L[ℂ] H => S w) hJF.eq.symm
  have hGJ (w : H) : G (J w) = J (G w) :=
    congrArg (fun S : H →L[ℂ] H => S w) hJG.eq.symm
  have hFG' (w : H) : F (G w) = G (F w) :=
    congrArg (fun S : H →L[ℂ] H => S w) hFG.eq
  constructor
  · calc
      _ = J (F (F u) + F (G v)) := by rw [hFJ, map_add]
      _ = J ((F * F + G * G) u) := by
        rw [hFG', hW]
        rfl
      _ = (J * (F * F + G * G)) u := rfl
      _ = u := by rw [hinv]; rfl
  · calc
      _ = J (G (F u) + G (G v)) := by rw [hGJ, map_add]
      _ = J ((F * F + G * G) v) := by
        rw [← hFG', ← hW]
        rfl
      _ = (J * (F * F + G * G)) v := rfl
      _ = v := by rw [hinv]; rfl

/-- The normalized actual coefficient vector determined by both genuine radial K Cauchy data. -/
def radialCoefficient (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (a : ℝ) (ha : 0 < a)
    (u v : H) : H :=
  cfcHom (R := ℝ) hM (cauchyInverseProfile (operatorCoordinate M) a ha)
    (physicalKOperator M hM a (radialBaseHeight a) u +
      physicalKFirstOperator M hM a (radialBaseHeight a) v)

lemma radialCoefficient_initial (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a : ℝ} (ha : 0 < a) (u v : H)
    (hW : physicalKOperator M hM a (radialBaseHeight a) v =
      physicalKFirstOperator M hM a (radialBaseHeight a) u) :
    physicalKOperator M hM a (radialBaseHeight a) (radialCoefficient M hM a ha u v) = u ∧
      physicalKFirstOperator M hM a (radialBaseHeight a) (radialCoefficient M hM a ha u v) = v := by
  have hinv := congrArg (cfcHom (R := ℝ) hM)
    (cauchyInverse_mul_denominator (operatorCoordinate M) a ha)
  simp only [map_mul, cauchyDenominatorProfile, map_add, pow_two, map_one] at hinv
  exact reconstruct_cauchy_data _ _ _
    (cfcHom_commute_profiles M hM _ _) (cfcHom_commute_profiles M hM _ _)
    (cfcHom_commute_profiles M hM _ _) hinv u v hW

omit [CompleteSpace H] in
lemma radialPotential_continuousOn (M : H →L[ℂ] H) (a : ℝ) :
    ContinuousOn (fun y : ℝ => ((a ^ 2 : ℝ) • ContinuousLinearMap.id ℂ H -
      (1 / y ^ 2 : ℝ) • M).restrictScalars ℝ) (Ioi 0) := by
  have hquot : ContinuousOn (fun y : ℝ => 1 / y ^ 2) (Ioi 0) :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun y hy => pow_ne_zero _ (ne_of_gt hy))
  exact (ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ).continuous.comp_continuousOn
    (continuousOn_const.sub (hquot.smul continuousOn_const))

/-- Every actual polynomially bounded Hilbert-space solution of the bounded spectral radial
operator equation is the genuine K functional calculus applied to its concrete coefficient vector. -/
theorem eq_physicalKOperator_of_linear_growth (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a : ℝ} (ha : 0 < a) {V Vp : ℝ → H}
    (hV : ∀ y, 0 < y → HasDerivAt V (Vp y) y)
    (hVp : ∀ y, 0 < y → HasDerivAt Vp (a ^ 2 • V y - (1 / y ^ 2 : ℝ) • M (V y)) y)
    {D : ℝ} (hD : 0 ≤ D)
    (hpoly : ∀ᶠ y : ℝ in atTop, ‖V y‖ ≤ D * y ∧ ‖Vp y‖ ≤ D * y) :
    ∀ y, 0 < y →
      V y = physicalKOperator M hM a y
          (radialCoefficient M hM a ha (V (radialBaseHeight a)) (Vp (radialBaseHeight a))) ∧
      Vp y = physicalKFirstOperator M hM a y
          (radialCoefficient M hM a ha (V (radialBaseHeight a)) (Vp (radialBaseHeight a))) := by
  let ρ := radialCoefficient M hM a ha (V (radialBaseHeight a)) (Vp (radialBaseHeight a))
  have hW := operatorKWronskian_eq_zero M hM ha hV hVp hD hpoly
  have hinitial := radialCoefficient_initial M hM ha (V (radialBaseHeight a)) (Vp (radialBaseHeight a))
    (hW (radialBaseHeight a) (radialBaseHeight_pos ha))
  have hK (y : ℝ) (hy : 0 < y) :
      HasDerivAt (fun y => physicalKOperator M hM a y ρ) (physicalKFirstOperator M hM a y ρ) y := by
    have hh := hasDerivAt_complexOperator_apply (physicalKOperator_hasDerivAt M hM ha hy)
      (hasDerivAt_const y ρ)
    simpa only [map_zero, add_zero] using hh
  have hKp (y : ℝ) (hy : 0 < y) :
      HasDerivAt (fun y => physicalKFirstOperator M hM a y ρ)
        (a ^ 2 • physicalKOperator M hM a y ρ - (1 / y ^ 2 : ℝ) • M (physicalKOperator M hM a y ρ)) y := by
    have hh := hasDerivAt_complexOperator_apply (physicalKFirstOperator_hasDerivAt M hM ha hy)
      (hasDerivAt_const y ρ)
    rw [map_zero, add_zero, physicalKOperator_equation M hM ha hy] at hh
    exact hh
  exact VectorODE.eq_of_initial_data (radialPotential_continuousOn M a) hV hVp hK hKp
    (radialBaseHeight_pos ha) hinitial.1.symm hinitial.2.symm

end Erdos287.KuznetsovRadial
