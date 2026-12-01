import Erdos287.KuznetsovRadial.InverseWatsonProfile
import Erdos287.KuznetsovRadial.KOperator
import Erdos287.KuznetsovRadial.BandFactorization

/-! Actual operator and Hilbert Gram inversion of the order-doubled DI K kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter SpectralResolution
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The genuine native K value in the continuous calculus of a bounded surface spectral band. -/
def nativeKValueOperator (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (x : ℝ) : H →L[ℂ] H :=
  cfcHom (R := ℝ) hM (kProfile (operatorCoordinate M) x)

/-- The genuine order-doubled DI K value on the same actual bounded spectral operator. -/
def doubleKValueOperator (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (x : ℝ) : H →L[ℂ] H :=
  cfcHom (R := ℝ) hM (kProfile (doubleOrderCoordinate (operatorCoordinate M)) x)

lemma nativeKValueOperator_isSelfAdjoint (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (x : ℝ) :
    IsSelfAdjoint (nativeKValueOperator M hM x) :=
  real_cfcHom_isSelfAdjoint M hM _

lemma cfc_inverseWatsonProductProfile (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (P d : ℝ) :
    (cfcL (R := ℝ) hM) (inverseWatsonProductProfile (operatorCoordinate M) P d) =
      nativeKValueOperator M hM (watsonLeftArgument P d) *
        nativeKValueOperator M hM (watsonRightArgument P d) := by
  change cfcHom (R := ℝ) hM (kProfile (operatorCoordinate M) (watsonLeftArgument P d) *
    kProfile (operatorCoordinate M) (watsonRightArgument P d)) = _
  rw [map_mul]
  rfl

theorem integrable_inverseWatson_operator (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {P : ℝ} (hP : 0 < P) :
    Integrable (fun d : ℝ => nativeKValueOperator M hM (watsonLeftArgument P d) *
      nativeKValueOperator M hM (watsonRightArgument P d)) := by
  have hi := (cfcL (R := ℝ) hM).integrable_comp
    (integrable_inverseWatsonProductProfile (operatorCoordinate M) hP)
  simpa only [cfc_inverseWatsonProductProfile] using hi

/-- Strong operator-norm Bochner inversion of the actual order-doubled K multiplier. -/
theorem inverse_watson_operator (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) {P : ℝ} (hP : 0 < P) :
    (1 / (2 * Real.pi) : ℝ) • (∫ d : ℝ,
      nativeKValueOperator M hM (watsonLeftArgument P d) *
        nativeKValueOperator M hM (watsonRightArgument P d)) = doubleKValueOperator M hM P := by
  have h := congrArg (cfcL (R := ℝ) hM) (inverse_watson_profile (operatorCoordinate M) hP)
  rw [map_smul, ← (cfcL (R := ℝ) hM).integral_comp_comm
    (integrable_inverseWatsonProductProfile (operatorCoordinate M) hP)] at h
  simp_rw [cfc_inverseWatsonProductProfile] at h
  exact h

private def operatorPairingMap (u v : H) : (H →L[ℂ] H) →L[ℝ] ℂ :=
  ((innerSL ℂ u).restrictScalars ℝ).comp ((ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ)

lemma nativeKValueOperator_product_pairing (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (a b : ℝ) (u v : H) :
    inner ℂ u ((nativeKValueOperator M hM a * nativeKValueOperator M hM b) v) =
      inner ℂ (nativeKValueOperator M hM a u) (nativeKValueOperator M hM b v) :=
  ((nativeKValueOperator_isSelfAdjoint M hM a).isSymmetric u (nativeKValueOperator M hM b v)).symm

theorem integrable_inverseWatson_gram (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {P : ℝ} (hP : 0 < P) (u v : H) :
    Integrable (fun d : ℝ => inner ℂ (nativeKValueOperator M hM (watsonLeftArgument P d) u)
      (nativeKValueOperator M hM (watsonRightArgument P d) v)) := by
  have hi := (operatorPairingMap u v).integrable_comp (integrable_inverseWatson_operator M hM hP)
  change Integrable (fun d : ℝ => inner ℂ u
    ((nativeKValueOperator M hM (watsonLeftArgument P d) *
      nativeKValueOperator M hM (watsonRightArgument P d)) v)) at hi
  simpa only [nativeKValueOperator_product_pairing] using hi

/-- The actual DI K multiplier pairing is the absolutely convergent integral of native
radial Gram pairings in the same Hilbert space. -/
theorem inverse_watson_gram (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) {P : ℝ} (hP : 0 < P) (u v : H) :
    (1 / (2 * Real.pi) : ℝ) • (∫ d : ℝ,
      inner ℂ (nativeKValueOperator M hM (watsonLeftArgument P d) u)
        (nativeKValueOperator M hM (watsonRightArgument P d) v)) =
      inner ℂ u (doubleKValueOperator M hM P v) := by
  have h := congrArg (operatorPairingMap u v) (inverse_watson_operator M hM hP)
  rw [map_smul, ← (operatorPairingMap u v).integral_comp_comm
    (integrable_inverseWatson_operator M hM hP)] at h
  change (1 / (2 * Real.pi) : ℝ) • (∫ d : ℝ,
    inner ℂ u ((nativeKValueOperator M hM (watsonLeftArgument P d) *
      nativeKValueOperator M hM (watsonRightArgument P d)) v)) = _ at h
  simp_rw [nativeKValueOperator_product_pairing] at h
  exact h

/-- In particular the inverse kernel applies to the actual quotient-surface coefficient
vectors and its actual finite-band Laplacian. -/
theorem band_inverse_watson_gram {N : ℕ} (hN : 0 < N) (T : ℝ)
    (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) {P : ℝ} (hP : 0 < P) :
    (1 / (2 * Real.pi) : ℝ) • (∫ d : ℝ, inner ℂ
      (nativeKValueOperator (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (watsonLeftArgument P d) (bandRadialCoefficient hN T m hm))
      (nativeKValueOperator (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (watsonRightArgument P d) (bandRadialCoefficient hN T n hn))) =
      inner ℂ (bandRadialCoefficient hN T m hm)
        (doubleKValueOperator (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) P
          (bandRadialCoefficient hN T n hn)) :=
  inverse_watson_gram _ _ hP _ _

end

end Erdos287.KuznetsovRadial
