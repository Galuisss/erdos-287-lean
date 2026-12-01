module

public import Erdos287.SpectralResolution.InverseMoment.Regularization
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

open scoped InnerProductSpace CompactlySupported NNReal ENNReal Topology
open MeasureTheory Filter

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A dual energy bound pays for the inverse spectral moment at the zero endpoint. -/
theorem inverse_moment_scalarMeasure_of_energy_bound
    (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (g : H)
    (hpos : ∀ t ∈ spectrum ℝ M, 0 ≤ t)
    (hzero : ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM g, (t : ℝ) ≠ 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hdual : ∀ x : H, ‖inner ℂ x g‖ ^ 2 ≤ C * (inner ℂ x (M x)).re) :
    Integrable (fun t : spectrum ℝ M => (t : ℝ)⁻¹) (scalarMeasure M hM g) ∧
      (∫ t : spectrum ℝ M, (t : ℝ)⁻¹ ∂scalarMeasure M hM g) ≤ C := by
  let μ := scalarMeasure M hM g
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let f (n : ℕ) := inverseRegularizer M hpos (ε n) (hε n)
  have hfi (n : ℕ) : Integrable (f n) μ :=
    (show C_c(spectrum ℝ M, ℝ) from
      ⟨f n, HasCompactSupport.of_compactSpace _⟩).integrable
  have hf0 (n : ℕ) (t : spectrum ℝ M) : 0 ≤ f n t := by
    exact inv_nonneg.mpr (le_of_lt (add_pos_of_pos_of_nonneg (hε n) (hpos t t.prop)))
  have hbound (n : ℕ) : (∫⁻ t, ‖f n t‖ₑ ∂μ) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hfi n)]
    have hnorm : (fun t => ‖f n t‖) = fun t => f n t := by
      funext t
      exact Real.norm_of_nonneg (hf0 n t)
    rw [hnorm]
    exact ENNReal.ofReal_le_ofReal
      (integral_inverseRegularizer_le_of_energy_bound M hM g hpos C hC hdual (ε n) (hε n))
  have hlim : ∀ᵐ t : spectrum ℝ M ∂μ,
      Tendsto (fun n => f n t) atTop (𝓝 ((t : ℝ)⁻¹)) := by
    filter_upwards [hzero] with t ht
    have heps : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hh := (heps.add_const (t : ℝ)).inv₀ (by simpa using ht)
    simpa only [f, inverseRegularizer, ContinuousMap.coe_mk, zero_add] using hh
  have hfat : (∫⁻ t : spectrum ℝ M, ‖(t : ℝ)⁻¹‖ₑ ∂μ) ≤ ENNReal.ofReal C := by
    have heq : (∫⁻ t : spectrum ℝ M, liminf (fun n => ‖f n t‖ₑ) atTop ∂μ) =
        ∫⁻ t : spectrum ℝ M, ‖(t : ℝ)⁻¹‖ₑ ∂μ :=
      lintegral_congr_ae (by filter_upwards [hlim] with t ht using ht.enorm.liminf_eq)
    rw [← heq]
    exact (lintegral_liminf_le' fun n => (hfi n).aestronglyMeasurable.enorm).trans
      (liminf_le_of_frequently_le' (.of_forall hbound))
  have hi : Integrable (fun t : spectrum ℝ M => (t : ℝ)⁻¹) μ :=
    ⟨(measurable_inv.comp measurable_subtype_coe).aestronglyMeasurable,
      lt_of_le_of_lt hfat ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_⟩
  have hb : (∫ t : spectrum ℝ M, ‖(t : ℝ)⁻¹‖ ∂μ) ≤ C := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm hi] at hfat
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hfat
  exact (integral_mono hi hi.norm (fun t => le_abs_self _)).trans hb

/-- The real-line spectral measure inherits the inverse moment estimate. -/
theorem inverse_moment_realScalarMeasure_of_energy_bound
    (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (g : H)
    (hpos : ∀ t ∈ spectrum ℝ M, 0 ≤ t)
    (hzero : realScalarMeasure M hM g {0} = 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hdual : ∀ x : H, ‖inner ℂ x g‖ ^ 2 ≤ C * (inner ℂ x (M x)).re) :
    Integrable (fun t : ℝ => t⁻¹) (realScalarMeasure M hM g) ∧
      (∫ t : ℝ, t⁻¹ ∂realScalarMeasure M hM g) ≤ C := by
  have hz : ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM g, (t : ℝ) ≠ 0 := by
    rw [realScalarMeasure, Measure.map_apply measurable_subtype_coe (measurableSet_singleton 0)] at hzero
    rw [ae_iff]
    simpa only [not_not, Set.preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff] using hzero
  obtain ⟨hi, hb⟩ := inverse_moment_scalarMeasure_of_energy_bound M hM g hpos hz C hC hdual
  constructor
  · rw [realScalarMeasure, integrable_map_measure measurable_inv.aestronglyMeasurable
      measurable_subtype_coe.aemeasurable]
    exact hi
  · rw [realScalarMeasure, integral_map_of_stronglyMeasurable measurable_subtype_coe
      measurable_inv.stronglyMeasurable]
    exact hb

end Erdos287.SpectralResolution
