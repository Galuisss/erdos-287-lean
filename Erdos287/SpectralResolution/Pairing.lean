module

public import Erdos287.SpectralResolution.Algebra
public import Erdos287.SpectralResolution.MatrixMeasure

@[expose] public section

noncomputable section

open scoped InnerProductSpace NNReal ENNReal Topology
open MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Complex polarization of a real quadratic functional. -/
def polarizedValue (q : H → ℝ) (u v : H) : ℂ :=
  ((q (u + v) : ℂ) - q (u - v) - Complex.I * q (u + Complex.I • v) +
    Complex.I * q (u - Complex.I • v)) / 4

theorem selfAdjoint_pairing_polarization (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (u v : H) :
    inner ℂ u (T v) = polarizedValue (fun w => (inner ℂ w (T w)).re) u v := by
  have hd (w : H) : inner ℂ (T w) w = ((inner ℂ w (T w)).re : ℂ) := by
    apply Complex.ext
    · change (inner ℂ (T w) w).re = (inner ℂ w (T w)).re
      exact congrArg Complex.re (hT.isSymmetric w w)
    · change (inner ℂ (T w) w).im = 0
      exact hT.isSymmetric.im_inner_apply_self w
  have hi := inner_map_polarization' (T : H →ₗ[ℂ] H) u v
  change inner ℂ (T u) v =
    (inner ℂ (T (u + v)) (u + v) - inner ℂ (T (u - v)) (u - v) -
      Complex.I * inner ℂ (T (u + Complex.I • v)) (u + Complex.I • v) +
      Complex.I * inner ℂ (T (u - Complex.I • v)) (u - Complex.I • v)) / 4 at hi
  have hsym : inner ℂ (T u) v = inner ℂ u (T v) := hT.isSymmetric u v
  rw [hsym] at hi
  simp only [hd] at hi
  exact hi

/-- The scalar spectral integral against the matrix measure, expressed by its polarization
into four finite positive measures. -/
def matrixSpectralIntegral (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : ℝ → ℝ) (u v : H) : ℂ :=
  polarizedValue (fun w => ∫ t, f t ∂realScalarMeasure R hR w) u v

namespace BoundedBorelFunction

/-- Restriction of a real Borel function to an operator's real spectrum. -/
def restrictSpectrum (R : H →L[ℂ] H) (f : BoundedBorelFunction ℝ) :
    BoundedBorelFunction (spectrum ℝ R) where
  toFun t := f t
  measurable := f.measurable.comp measurable_subtype_coe
  bound := f.bound
  norm_le t := f.norm_le t

end BoundedBorelFunction

/-- The bounded Borel spectral calculus on functions defined on the real line. -/
def realBoundedBorelCalculus (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction ℝ) : H →L[ℂ] H :=
  boundedBorelCalculus R hR (f.restrictSpectrum R)

theorem realBoundedBorelCalculus_re_inner (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction ℝ) (u : H) :
    (inner ℂ u (realBoundedBorelCalculus R hR f u)).re = ∫ t, f t ∂realScalarMeasure R hR u := by
  rw [realScalarMeasure, integral_map_of_stronglyMeasurable (f := f)
    measurable_subtype_coe f.measurable.stronglyMeasurable]
  exact boundedBorelCalculus_re_inner R hR (f.restrictSpectrum R) u

/-- The bounded Borel spectral integral identity for arbitrary pairs of Hilbert vectors. -/
theorem realBoundedBorelCalculus_pairing (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction ℝ) (u v : H) :
    inner ℂ u (realBoundedBorelCalculus R hR f v) = matrixSpectralIntegral R hR f u v := by
  have ht : IsSelfAdjoint (realBoundedBorelCalculus R hR f) :=
    boundedBorelCalculus_isSelfAdjoint R hR (f.restrictSpectrum R)
  rw [selfAdjoint_pairing_polarization (realBoundedBorelCalculus R hR f) ht u v]
  unfold matrixSpectralIntegral
  congr 1
  funext w
  exact realBoundedBorelCalculus_re_inner R hR f w

/-- The matrix spectral integral of a Borel indicator is the complex matrix measure. -/
theorem matrixSpectralIntegral_indicator (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (B : Set ℝ) (hB : MeasurableSet B) (u v : H) :
    matrixSpectralIntegral R hR (B.indicator (fun _ => 1)) u v = matrixMeasure R hR u v B := by
  rw [matrixMeasure_apply R hR u v B hB,
    selfAdjoint_pairing_polarization _ (realProjection_isStarProjection R hR B hB).isSelfAdjoint]
  unfold matrixSpectralIntegral
  congr 1
  funext w
  change (∫ t, B.indicator (1 : ℝ → ℝ) t ∂realScalarMeasure R hR w) = _
  rw [integral_indicator_one hB]
  simpa only [Complex.ofReal_re] using
    (congrArg Complex.re (realProjection_inner R hR B hB w)).symm

/-- The continuous spectral integral identity for arbitrary Hilbert-vector pairs. -/
theorem cfc_pairing (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : ℝ → ℝ) (hf : Continuous f) (u v : H) :
    inner ℂ u (cfc f R v) = matrixSpectralIntegral R hR f u v := by
  have ht : IsSelfAdjoint (cfc f R) := by
    rw [cfc_apply f R hR hf.continuousOn]
    exact real_cfcHom_isSelfAdjoint R hR _
  rw [selfAdjoint_pairing_polarization (cfc f R) ht u v]
  unfold matrixSpectralIntegral
  congr 1
  funext w
  exact (integral_realScalarMeasure R hR w f hf).symm

theorem realBoundedBorelCalculus_mul (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g : BoundedBorelFunction ℝ) :
    realBoundedBorelCalculus R hR (f.mul g) =
      realBoundedBorelCalculus R hR f * realBoundedBorelCalculus R hR g :=
  boundedBorelCalculus_mul R hR (f.restrictSpectrum R) (g.restrictSpectrum R)

/-- A bounded complex Borel function. -/
structure ComplexBoundedBorelFunction (K : Type*) [MeasurableSpace K] where
  toFun : K → ℂ
  measurable : Measurable toFun
  bound : ℝ≥0
  norm_le : ∀ t, ‖toFun t‖ ≤ bound

namespace ComplexBoundedBorelFunction
variable {K : Type*} [MeasurableSpace K]
instance : CoeFun (ComplexBoundedBorelFunction K) (fun _ => K → ℂ) := ⟨toFun⟩

/-- Real part as a bounded real Borel function. -/
def re (f : ComplexBoundedBorelFunction K) : BoundedBorelFunction K where
  toFun t := (f t).re
  measurable := Complex.continuous_re.measurable.comp f.measurable
  bound := f.bound
  norm_le t := (Complex.abs_re_le_norm (f t)).trans (f.norm_le t)

/-- Imaginary part as a bounded real Borel function. -/
def im (f : ComplexBoundedBorelFunction K) : BoundedBorelFunction K where
  toFun t := (f t).im
  measurable := Complex.continuous_im.measurable.comp f.measurable
  bound := f.bound
  norm_le t := (Complex.abs_im_le_norm (f t)).trans (f.norm_le t)

end ComplexBoundedBorelFunction

/-- The full complex bounded Borel calculus, formed from its real and imaginary parts. -/
def complexBoundedBorelCalculus (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : ComplexBoundedBorelFunction ℝ) : H →L[ℂ] H :=
  realBoundedBorelCalculus R hR f.re + Complex.I • realBoundedBorelCalculus R hR f.im

/-- The complex spectral integral, obtained by real and imaginary linearity. -/
def complexMatrixSpectralIntegral (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : ComplexBoundedBorelFunction ℝ) (u v : H) : ℂ :=
  matrixSpectralIntegral R hR f.re u v + Complex.I * matrixSpectralIntegral R hR f.im u v

/-- The complex bounded Borel spectral integral identity for arbitrary vector pairs. -/
theorem complexBoundedBorelCalculus_pairing (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : ComplexBoundedBorelFunction ℝ) (u v : H) :
    inner ℂ u (complexBoundedBorelCalculus R hR f v) = complexMatrixSpectralIntegral R hR f u v := by
  rw [complexBoundedBorelCalculus, add_apply, smul_apply, inner_add_right, inner_smul_right,
    realBoundedBorelCalculus_pairing, realBoundedBorelCalculus_pairing]
  rfl

/-- The matrix spectral integral for the unbounded positive operator. -/
def operatorMatrixSpectralIntegral {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (D : HilbertResolvent.EnergyEmbedding H V)
    (u v : H) : ℂ :=
  polarizedValue (fun w => ∫ r : ℝ, r ∂operatorScalarMeasure D w) u v

/-- The unbounded spectral integral identity for vectors in the actual operator domain. -/
theorem operator_pairing_spectral {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (D : HilbertResolvent.EnergyEmbedding H V)
    (x y : D.operator.domain) :
    inner ℂ (x : H) (D.operator y) = operatorMatrixSpectralIntegral D x y := by
  have hd (z : D.operator.domain) : inner ℂ (D.operator z) (z : H) =
      (∫ r : ℝ, r ∂operatorScalarMeasure D z : ℝ) :=
    (D.operator_isFormalAdjoint z z).trans (operator_inner_spectral D z)
  have hp : inner ℂ (D.operator x) (y : H) =
      (inner ℂ (D.operator (x + y)) ((x + y : D.operator.domain) : H) -
        inner ℂ (D.operator (x - y)) ((x - y : D.operator.domain) : H) -
        Complex.I * inner ℂ (D.operator (x + Complex.I • y))
          ((x + Complex.I • y : D.operator.domain) : H) +
        Complex.I * inner ℂ (D.operator (x - Complex.I • y))
          ((x - Complex.I • y : D.operator.domain) : H)) / 4 := by
    simp only [LinearPMap.map_add, LinearPMap.map_sub, LinearPMap.map_smul,
      Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [D.operator_isFormalAdjoint x y] at hp
  rw [hd, hd, hd, hd] at hp
  exact hp

end Erdos287.SpectralResolution
