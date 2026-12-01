import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Scales
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory
open scoped SchwartzMap FourierTransform

theorem typeISecond_integral_complex_eq_iterated (f : ℝ × ℝ → ℂ)
    (hf : Integrable f (volume.prod volume)) :
    (∫ ξ : ℂ, f (ξ.re, ξ.im)) = ∫ s : ℝ, ∫ t : ℝ, f (s, t) := by
  have he := Complex.volume_preserving_equiv_real_prod.integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding f
  apply Eq.trans he
  rw [Measure.volume_eq_prod]
  exact integral_prod f hf

theorem typeISecond_c_profile_integrable (a Y H W V K x : ℝ)
    (hY : 100 * Real.exp 6 ≤ Y) (hx : 0 < x) :
    Integrable (fun p : ℝ × ℝ ↦
      (geometricMellinPhase (-p.1) V * geometricMellinPhase (p.2 - p.1) K) *
        geometricMellinPhase ((p.1 + p.2) / 2) H * geometricMellinPhase ((p.2 - p.1) / 2) W *
          (typeISecondCSourceTest a Y hY p.1 p.2).physical x) (volume.prod volume) := by
  have hμ : Integrable (fun s : ℝ ↦ ‖typeIFirstMellinDensity DICutoff.order 0 a s‖) :=
    (typeIFirstMellinDensity_integrable DICutoff.order 0 a).norm
  have hν : Integrable (fun t : ℝ ↦ ‖typeISecondLogPhiDensity DICutoff.order t‖) :=
    (𝓕 (typeISecondLogPhiSchwartz DICutoff.order)).integrable.norm
  apply ((hμ.mul_prod hν).const_mul ‖(typeISecondWideBump DICutoff.order Y hY).physical x‖).mono'
  · apply Continuous.aestronglyMeasurable
    simp_rw [typeISecondCSourceTest_physical a hY _ _ hx]
    unfold geometricMellinPhase typeIFirstMellinDensity typeISecondLogPhiDensity
    fun_prop
  · apply Filter.Eventually.of_forall
    intro p
    rw [typeISecondCSourceTest_physical a hY p.1 p.2 hx]
    simp only [norm_mul, geometricMellinPhase_norm, one_mul, mul_one]
    exact le_of_eq (by ring)

theorem typeISecond_c_profile_dyadic_complex {Y U V P Q C D ε u v c h w : ℝ}
    (hY : 100 * Real.exp 6 ≤ Y) (hU : 0 < U) (hV : 0 < V)
    (hP : 0 < P) (hQ : 0 < Q) (hC : 0 < C)
    (hu : U ≤ u ∧ u ≤ 2 * U) (hv : V ≤ v ∧ v ≤ 2 * V)
    (hc : 0 < c) (hh : P ≤ h ∧ h ≤ 2 * P) (hw : Q ≤ w ∧ w ≤ 2 * Q)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q))) :
    DICutoff.schwartzPhi DICutoff.order (c / C) *
      (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (ε * D * h / (v * c)) =
      ∫ ξ : ℂ,
        (geometricMellinPhase (-ξ.re) (v / V) *
          geometricMellinPhase (ξ.im - ξ.re) (typeISecondCPhaseScale Y P Q C u v)) *
          geometricMellinPhase ((ξ.re + ξ.im) / 2) (h / P) *
          geometricMellinPhase ((ξ.im - ξ.re) / 2) (w / Q) *
            (typeISecondCSourceTest (ε * D * P / (2 * V * C)) Y hY ξ.re ξ.im).physical
              (typeISecondPhysicalArgument u v c h w) := by
  have hu0 := hU.trans_le hu.1
  have hv0 := hV.trans_le hv.1
  have hh0 := hP.trans_le hh.1
  have hw0 := hQ.trans_le hw.1
  have hx : 0 < typeISecondPhysicalArgument u v c h w := by unfold typeISecondPhysicalArgument; positivity
  rw [typeISecond_c_profile_dyadic_mellin hY hU hV hP hQ hC hu hv hc hh hw hscale]
  exact (typeISecond_integral_complex_eq_iterated _
    (typeISecond_c_profile_integrable (ε * D * P / (2 * V * C)) Y (h / P) (w / Q) (v / V)
      (typeISecondCPhaseScale Y P Q C u v) (typeISecondPhysicalArgument u v c h w) hY hx)).symm

end

end Erdos287.PairPrimeMoment
