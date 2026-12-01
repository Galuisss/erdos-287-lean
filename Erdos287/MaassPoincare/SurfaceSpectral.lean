module

public import Erdos287.MaassPoincare.SurfaceFriedrichs
public import Erdos287.SpectralResolution.All

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The actual scalar spectral measure of the genuine Friedrichs surface Laplacian. -/
def surfaceSpectralMeasure {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) : Measure ℝ :=
  SpectralResolution.operatorScalarMeasure (surfaceEnergyEmbedding hN) u

instance {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) : IsFiniteMeasure (surfaceSpectralMeasure hN u) :=
  inferInstanceAs (IsFiniteMeasure (SpectralResolution.operatorScalarMeasure (surfaceEnergyEmbedding hN) u))

/-- The genuine surface projection-valued spectral measure, derived from its actual resolvent. -/
def surfaceSpectralProjection {N : ℕ} (hN : 0 < N) (B : Set ℝ) (hB : MeasurableSet B) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  SpectralResolution.operatorProjection (surfaceEnergyEmbedding hN) B hB

lemma surfaceSpectralProjection_isStarProjection {N : ℕ} (hN : 0 < N)
    (B : Set ℝ) (hB : MeasurableSet B) : IsStarProjection (surfaceSpectralProjection hN B hB) :=
  SpectralResolution.operatorProjection_isStarProjection _ _ _

lemma surfaceSpectralProjection_univ {N : ℕ} (hN : 0 < N) :
    surfaceSpectralProjection hN univ MeasurableSet.univ = 1 :=
  SpectralResolution.operatorProjection_univ _

lemma surfaceSpectralProjection_inter {N : ℕ} (hN : 0 < N)
    (B C : Set ℝ) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    surfaceSpectralProjection hN (B ∩ C) (hB.inter hC) =
      surfaceSpectralProjection hN B hB * surfaceSpectralProjection hN C hC :=
  SpectralResolution.operatorProjection_inter _ _ _ _ _

lemma surfaceSpectralProjection_hasSum {N : ℕ} (hN : 0 < N)
    (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n))
    (hdisj : Pairwise fun n m => Disjoint (B n) (B m)) (u : Lp ℂ 2 (quotientArea N)) :
    HasSum (fun n => surfaceSpectralProjection hN (B n) (hB n) u)
      (surfaceSpectralProjection hN (⋃ n, B n) (MeasurableSet.iUnion hB) u) :=
  SpectralResolution.operatorProjection_hasSum (surfaceEnergyEmbedding hN) B hB hdisj u

lemma surfaceSpectralProjection_inner {N : ℕ} (hN : 0 < N)
    (B : Set ℝ) (hB : MeasurableSet B) (u : Lp ℂ 2 (quotientArea N)) :
    inner ℂ u (surfaceSpectralProjection hN B hB u) = ((surfaceSpectralMeasure hN u).real B : ℂ) :=
  SpectralResolution.operatorProjection_inner _ _ _ _

lemma surfaceSpectralMeasure_nonnegative_support {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) : surfaceSpectralMeasure hN u (Iio 0) = 0 :=
  SpectralResolution.operatorScalarMeasure_nonnegative_support _ _

lemma surfaceSpectralProjection_nonnegative_support {N : ℕ} (hN : 0 < N) :
    surfaceSpectralProjection hN (Iio 0) measurableSet_Iio = 0 :=
  SpectralResolution.operatorProjection_nonnegative_support _

/-- The actual surface Laplacian domain is exactly the finite-second-spectral-moment domain. -/
lemma surfaceLaplacian_domain_iff_integrable_square {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) :
    u ∈ (surfaceLaplacian hN).domain ↔ Integrable (fun r : ℝ => r ^ 2) (surfaceSpectralMeasure hN u) :=
  SpectralResolution.operator_domain_iff_integrable_square _ _

lemma surfaceLaplacian_norm_sq_spectral {N : ℕ} (hN : 0 < N) (u : (surfaceLaplacian hN).domain) :
    ‖surfaceLaplacian hN u‖ ^ 2 = ∫ r : ℝ, r ^ 2 ∂surfaceSpectralMeasure hN u :=
  SpectralResolution.operator_norm_sq_spectral _ _

lemma surfaceLaplacian_inner_spectral {N : ℕ} (hN : 0 < N) (u : (surfaceLaplacian hN).domain) :
    inner ℂ u.val (surfaceLaplacian hN u) = (∫ r : ℝ, r ∂surfaceSpectralMeasure hN u : ℝ) :=
  SpectralResolution.operator_inner_spectral _ _

/-- A bounded spectral function transported through the actual inverse-resolvent parameter. -/
def surfaceParameterFunction (f : SpectralResolution.BoundedBorelFunction ℝ) :
    SpectralResolution.BoundedBorelFunction ℝ where
  toFun t := f (SpectralResolution.operatorParameter t)
  measurable := f.measurable.comp SpectralResolution.operatorParameter_measurable
  bound := f.bound
  norm_le _t := f.norm_le _

/-- The actual bounded Borel functional calculus of the true nonnegative surface Laplacian. -/
def surfaceBorelCalculus {N : ℕ} (hN : 0 < N) (f : SpectralResolution.BoundedBorelFunction ℝ) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  SpectralResolution.realBoundedBorelCalculus (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
    (surfaceParameterFunction f)

lemma surfaceBorelCalculus_re_inner {N : ℕ} (hN : 0 < N)
    (f : SpectralResolution.BoundedBorelFunction ℝ) (u : Lp ℂ 2 (quotientArea N)) :
    (inner ℂ u (surfaceBorelCalculus hN f u)).re = ∫ r : ℝ, f r ∂surfaceSpectralMeasure hN u := by
  rw [surfaceBorelCalculus, SpectralResolution.realBoundedBorelCalculus_re_inner]
  rw [surfaceSpectralMeasure, SpectralResolution.operatorScalarMeasure,
    integral_map_of_stronglyMeasurable (f := f) SpectralResolution.operatorParameter_measurable
      f.measurable.stronglyMeasurable]
  rfl

/-- The concrete polarized spectral integral for arbitrary actual surface `L²` vectors. -/
def surfaceMatrixSpectralIntegral {N : ℕ} (hN : 0 < N)
    (f : SpectralResolution.BoundedBorelFunction ℝ) (u v : Lp ℂ 2 (quotientArea N)) : ℂ :=
  SpectralResolution.polarizedValue (fun w => ∫ r : ℝ, f r ∂surfaceSpectralMeasure hN w) u v

lemma surfaceBorelCalculus_pairing {N : ℕ} (hN : 0 < N)
    (f : SpectralResolution.BoundedBorelFunction ℝ) (u v : Lp ℂ 2 (quotientArea N)) :
    inner ℂ u (surfaceBorelCalculus hN f v) = surfaceMatrixSpectralIntegral hN f u v := by
  rw [surfaceBorelCalculus, SpectralResolution.realBoundedBorelCalculus_pairing]
  unfold SpectralResolution.matrixSpectralIntegral surfaceMatrixSpectralIntegral
  congr 1
  funext w
  rw [surfaceSpectralMeasure, SpectralResolution.operatorScalarMeasure,
    integral_map_of_stronglyMeasurable (f := f) SpectralResolution.operatorParameter_measurable
      f.measurable.stronglyMeasurable]
  rfl

lemma surfaceBorelCalculus_mul {N : ℕ} (hN : 0 < N)
    (f g : SpectralResolution.BoundedBorelFunction ℝ) :
    surfaceBorelCalculus hN (f.mul g) = surfaceBorelCalculus hN f * surfaceBorelCalculus hN g :=
  by
    unfold surfaceBorelCalculus
    have he : surfaceParameterFunction (f.mul g) =
        (surfaceParameterFunction f).mul (surfaceParameterFunction g) := rfl
    rw [he]
    exact SpectralResolution.realBoundedBorelCalculus_mul _ _ _ _

end

end Erdos287.MaassPoincare
