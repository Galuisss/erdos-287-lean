module

public import Erdos287.MaassPoincare.Conjugation.Resolvent
public import Erdos287.MaassPoincare.Conjugation.RealCalculus

@[expose] public section

namespace Erdos287.MaassPoincare.Conjugation

open MeasureTheory Set SpectralResolution
open scoped ComplexConjugate

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {N : ℕ}

/-- Pointwise conjugation viewed as a bounded real-linear operator. -/
def realOperator : Lp ℂ 2 (quotientArea N) →L[ℝ] Lp ℂ 2 (quotientArea N) where
  toFun := conjugate
  map_add' := conjugate_add
  map_smul' r u := by
    apply Lp.ext
    filter_upwards [conjugate_ae (r • u), conjugate_ae u, Lp.coeFn_smul r u,
      Lp.coeFn_smul r (conjugate u)] with q hA hu hB hC
    simp only [RingHom.id_apply, hA, hB, hC, hu, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  cont := antiunitary.continuous

lemma surfaceBorelCalculus_conjugate (hN : 0 < N) (b : BoundedBorelFunction ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceBorelCalculus hN b (conjugate u) = conjugate (surfaceBorelCalculus hN b u) :=
  boundedBorelCalculus_realLinear (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
    realOperator (surfaceResolvent_conjugate hN) _ u

/-- The full genuine surface PVM commutes with pointwise complex conjugation. -/
lemma surfaceSpectralProjection_conjugate (hN : 0 < N) (B : Set ℝ) (hB : MeasurableSet B)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN B hB (conjugate u) =
      conjugate (surfaceSpectralProjection hN B hB u) :=
  boundedBorelCalculus_realLinear (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
    realOperator (surfaceResolvent_conjugate hN)
      (.indicator ((Subtype.val : spectrum ℝ (surfaceResolvent hN) → ℝ) ⁻¹'
        (operatorParameter ⁻¹' B))
        ((hB.preimage operatorParameter_measurable).preimage measurable_subtype_coe)) u

/-- Conjugate actual surface vectors have identical scalar spectral measures. -/
lemma surfaceSpectralMeasure_conjugate (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralMeasure hN (conjugate u) = surfaceSpectralMeasure hN u := by
  apply Measure.ext
  intro B hB
  have hp := surfaceSpectralProjection_inner hN B hB (conjugate u)
  rw [surfaceSpectralProjection_conjugate, conjugate_inner, surfaceSpectralProjection_inner] at hp
  simp only [Complex.conj_ofReal] at hp
  have he := Complex.ofReal_injective hp
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he.symm

end

end Erdos287.MaassPoincare.Conjugation
