module

public import Erdos287.SpectralResolution.Weighted

@[expose] public section

noncomputable section

open scoped InnerProductSpace CompactlySupported NNReal ENNReal Topology
open MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Erdos287.SpectralResolution

/-- Spectral change of variables from the resolvent to the positive unbounded operator. -/
def operatorParameter (t : ℝ) : ℝ := t⁻¹ - 1

theorem operatorParameter_measurable : Measurable operatorParameter :=
  measurable_inv.sub_const 1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Zero has zero scalar measure on the spectrum of an injective self-adjoint operator. -/
theorem scalarMeasure_ae_ne_zero (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (hinj : Function.Injective R) (u : H) :
    ∀ᵐ t : spectrum ℝ R ∂scalarMeasure R hR u, (t : ℝ) ≠ 0 := by
  have hz := realScalarMeasure_singleton_zero R hR hinj u
  rw [realScalarMeasure, Measure.map_apply measurable_subtype_coe (measurableSet_singleton 0)] at hz
  rw [ae_iff]
  simpa only [not_not, Set.preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff] using hz

/-- Vectors in the resolvent range have a square-integrable unbounded spectral parameter. -/
theorem operatorParameter_memLp_resolvent (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (hinj : Function.Injective R) (h : H) :
    MemLp (fun t : spectrum ℝ R => operatorParameter t) 2 (scalarMeasure R hR (R h)) := by
  let g : C(spectrum ℝ R, ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ R)
  have hm : Measurable (fun t : spectrum ℝ R => operatorParameter t) :=
    operatorParameter_measurable.comp measurable_subtype_coe
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have hmeasure : scalarMeasure R hR (R h) = weightedScalarMeasure R hR h g := by
    simpa only [g, cfcHom_id] using scalarMeasure_cfcHom R hR h g
  rw [hmeasure, weightedScalarMeasure]
  have hw : Measurable (fun t : spectrum ℝ R => ENNReal.ofReal ((g t) ^ 2)) :=
    g.continuous.measurable.pow_const 2 |>.ennreal_ofReal
  rw [integrable_withDensity_iff hw
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  let fc : C_c(spectrum ℝ R, ℝ) :=
    ⟨⟨fun t => (1 - (t : ℝ)) ^ 2, (continuous_const.sub continuous_subtype_val).pow 2⟩,
      HasCompactSupport.of_compactSpace _⟩
  apply fc.integrable.congr
  filter_upwards [scalarMeasure_ae_ne_zero R hR hinj h] with t ht
  change (1 - (t : ℝ)) ^ 2 = (operatorParameter t) ^ 2 * (ENNReal.ofReal ((g t) ^ 2)).toReal
  rw [ENNReal.toReal_ofReal (sq_nonneg _)]
  change (1 - (t : ℝ)) ^ 2 = ((t : ℝ)⁻¹ - 1) ^ 2 * (t : ℝ) ^ 2
  field_simp [ht]

/-- The cyclic integral of the unbounded parameter solves the resolvent equation. -/
theorem resolvent_cyclic_parameter (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (hinj : Function.Injective R) (u : H)
    (hu : MemLp (fun t : spectrum ℝ R => operatorParameter t) 2 (scalarMeasure R hR u)) :
    R (cyclicIsometry R hR u (hu.toLp (fun t : spectrum ℝ R => operatorParameter t))) = u - R u := by
  let g : C(spectrum ℝ R, ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ R)
  let kLp := hu.toLp (fun t : spectrum ℝ R => operatorParameter t)
  have hm : continuousMultiplier (scalarMeasure R hR u) g kLp =
      ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ (1 - g) := by
    apply Lp.ext
    filter_upwards [continuousMultiplier_coeFn (scalarMeasure R hR u) g kLp,
      hu.coeFn_toLp,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (scalarMeasure R hR u) (1 - g),
      scalarMeasure_ae_ne_zero R hR hinj u] with t ht hk hc htz
    rw [ht, show kLp t = operatorParameter t from hk, hc]
    change (t : ℝ) * ((t : ℝ)⁻¹ - 1) = 1 - (t : ℝ)
    field_simp [htz]
  have hi := cyclicIsometry_multiplier R hR u g kLp
  rw [hm, cyclicIsometry_continuous, map_sub, map_one,
    show cfcHom hR g = R from cfcHom_id hR] at hi
  simpa only [sub_apply, one_apply_eq_self] using hi.symm

theorem mem_range_of_operatorParameter_memLp (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (hinj : Function.Injective R) (u : H)
    (hu : MemLp (fun t : spectrum ℝ R => operatorParameter t) 2 (scalarMeasure R hR u)) :
    u ∈ R.range := by
  refine ⟨u + cyclicIsometry R hR u (hu.toLp (fun t : spectrum ℝ R => operatorParameter t)), ?_⟩
  change R (u + cyclicIsometry R hR u (hu.toLp (fun t : spectrum ℝ R => operatorParameter t))) = u
  rw [map_add, resolvent_cyclic_parameter R hR hinj u hu, add_sub_cancel]

/-- The resolvent range is precisely the square-integrable domain of `t⁻¹ - 1`. -/
theorem mem_range_iff_operatorParameter_memLp (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (hinj : Function.Injective R) (u : H) :
    u ∈ R.range ↔
      MemLp (fun t : spectrum ℝ R => operatorParameter t) 2 (scalarMeasure R hR u) := by
  constructor
  · rintro ⟨h, rfl⟩
    exact operatorParameter_memLp_resolvent R hR hinj h
  · exact mem_range_of_operatorParameter_memLp R hR hinj u

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The actual unbounded operator is the cyclic spectral integral of `t⁻¹ - 1`. -/
theorem operator_eq_cyclic_parameter (D : HilbertResolvent.EnergyEmbedding H V)
    (x : D.operator.domain) :
    D.operator x = cyclicIsometry D.resolvent D.resolvent_isSelfAdjoint (x : H)
      (((mem_range_iff_operatorParameter_memLp D.resolvent D.resolvent_isSelfAdjoint
        D.resolvent_injective x).mp x.prop).toLp (fun t : spectrum ℝ D.resolvent => operatorParameter t)) := by
  apply add_right_cancel (b := (x : H))
  apply D.resolvent_injective
  rw [D.operator_coordinates, map_add,
    resolvent_cyclic_parameter D.resolvent D.resolvent_isSelfAdjoint D.resolvent_injective]
  abel

/-- The scalar spectral measure of the unbounded positive operator. -/
def operatorScalarMeasure (D : HilbertResolvent.EnergyEmbedding H V) (u : H) : Measure ℝ :=
  (realScalarMeasure D.resolvent D.resolvent_isSelfAdjoint u).map operatorParameter

instance operatorScalarMeasure_isFinite (D : HilbertResolvent.EnergyEmbedding H V) (u : H) :
    IsFiniteMeasure (operatorScalarMeasure D u) :=
  inferInstanceAs (IsFiniteMeasure ((realScalarMeasure D.resolvent D.resolvent_isSelfAdjoint u).map
    operatorParameter))

/-- The spectral projections of the unbounded operator, obtained by the inverse-resolvent change. -/
def operatorProjection (D : HilbertResolvent.EnergyEmbedding H V)
    (B : Set ℝ) (hB : MeasurableSet B) : H →L[ℂ] H :=
  realProjection D.resolvent D.resolvent_isSelfAdjoint (operatorParameter ⁻¹' B)
    (hB.preimage operatorParameter_measurable)

theorem operatorProjection_isStarProjection (D : HilbertResolvent.EnergyEmbedding H V)
    (B : Set ℝ) (hB : MeasurableSet B) : IsStarProjection (operatorProjection D B hB) :=
  realProjection_isStarProjection _ _ _ _

theorem operatorProjection_univ (D : HilbertResolvent.EnergyEmbedding H V) :
    operatorProjection D Set.univ MeasurableSet.univ = 1 := realProjection_univ _ _

theorem operatorProjection_inter (D : HilbertResolvent.EnergyEmbedding H V)
    (B C : Set ℝ) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    operatorProjection D (B ∩ C) (hB.inter hC) = operatorProjection D B hB * operatorProjection D C hC :=
  realProjection_inter _ _ _ _ _ _

theorem operatorProjection_hasSum (D : HilbertResolvent.EnergyEmbedding H V)
    (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n))
    (hdisj : Pairwise fun n m => Disjoint (B n) (B m)) (u : H) :
    HasSum (fun n => operatorProjection D (B n) (hB n) u)
      (operatorProjection D (⋃ n, B n) (MeasurableSet.iUnion hB) u) := by
  have hh := realProjection_hasSum D.resolvent D.resolvent_isSelfAdjoint
    (fun n => operatorParameter ⁻¹' B n) (fun n => (hB n).preimage operatorParameter_measurable)
    (fun n m hnm => (hdisj hnm).preimage operatorParameter) u
  simpa only [operatorProjection, Set.preimage_iUnion] using hh

theorem operatorProjection_inner (D : HilbertResolvent.EnergyEmbedding H V)
    (B : Set ℝ) (hB : MeasurableSet B) (u : H) :
    inner ℂ u (operatorProjection D B hB u) = ((operatorScalarMeasure D u).real B : ℂ) := by
  rw [operatorScalarMeasure, measureReal_def,
    Measure.map_apply operatorParameter_measurable hB]
  exact realProjection_inner _ _ _ _ u

/-- The exact spectral square-integrability criterion for the actual operator domain. -/
theorem operator_domain_iff_integrable_square (D : HilbertResolvent.EnergyEmbedding H V) (u : H) :
    u ∈ D.operator.domain ↔ Integrable (fun r : ℝ => r ^ 2) (operatorScalarMeasure D u) := by
  rw [← memLp_two_iff_integrable_sq (f := fun r : ℝ => r)
    continuous_id.aestronglyMeasurable]
  rw [operatorScalarMeasure, memLp_map_measure_iff (g := fun r : ℝ => r) continuous_id.aestronglyMeasurable
    operatorParameter_measurable.aemeasurable]
  change u ∈ D.operator.domain ↔ MemLp operatorParameter 2
    (realScalarMeasure D.resolvent D.resolvent_isSelfAdjoint u)
  rw [realScalarMeasure, memLp_map_measure_iff (g := operatorParameter) operatorParameter_measurable.aestronglyMeasurable
    measurable_subtype_coe.aemeasurable]
  exact mem_range_iff_operatorParameter_memLp D.resolvent D.resolvent_isSelfAdjoint
    D.resolvent_injective u

/-- A general real cyclic spectral integral has the expected squared norm. -/
theorem cyclicIsometry_norm_sq (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : spectrum ℝ R → ℝ) (hf : MemLp f 2 (scalarMeasure R hR u)) :
    ‖cyclicIsometry R hR u (hf.toLp f)‖ ^ 2 = ∫ t, (f t) ^ 2 ∂scalarMeasure R hR u := by
  rw [LinearIsometry.norm_map, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht, Real.inner_apply, pow_two]

/-- The squared norm of the actual unbounded operator is its second spectral moment. -/
theorem operator_norm_sq_spectral (D : HilbertResolvent.EnergyEmbedding H V)
    (x : D.operator.domain) :
    ‖D.operator x‖ ^ 2 = ∫ r : ℝ, r ^ 2 ∂operatorScalarMeasure D x := by
  rw [operator_eq_cyclic_parameter, cyclicIsometry_norm_sq]
  rw [operatorScalarMeasure, integral_map_of_stronglyMeasurable (f := fun r : ℝ => r ^ 2) operatorParameter_measurable
    (continuous_id.pow 2).stronglyMeasurable]
  rw [realScalarMeasure, integral_map_of_stronglyMeasurable (f := fun r : ℝ => operatorParameter r ^ 2) measurable_subtype_coe
    (operatorParameter_measurable.pow_const 2).stronglyMeasurable]

/-- Matrix coefficient of a real cyclic spectral integral against its generating vector. -/
theorem cyclicIsometry_re_inner (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : Lp ℝ 2 (scalarMeasure R hR u)) :
    (inner ℂ u (cyclicIsometry R hR u f)).re = ∫ t, f t ∂scalarMeasure R hR u := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let e := cyclicIsometry R hR u
  let oneLp := ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ (1 : C(spectrum ℝ R, ℝ))
  have h1 : e oneLp = u := by simp [e, oneLp]
  have hi := e.inner_map_map oneLp f
  rw [h1, real_inner_eq_re_inner] at hi
  change (inner ℂ u (cyclicIsometry R hR u f)).re = inner ℝ oneLp f at hi
  rw [hi, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (scalarMeasure R hR u)
    (1 : C(spectrum ℝ R, ℝ))] with t ht
  rw [Real.inner_apply, show oneLp t = 1 from ht, one_mul]

/-- The first scalar spectral moment is the actual unbounded operator's quadratic form. -/
theorem operator_re_inner_spectral (D : HilbertResolvent.EnergyEmbedding H V)
    (x : D.operator.domain) :
    (inner ℂ (x : H) (D.operator x)).re = ∫ r : ℝ, r ∂operatorScalarMeasure D x := by
  rw [operator_eq_cyclic_parameter, cyclicIsometry_re_inner]
  rw [operatorScalarMeasure, integral_map_of_stronglyMeasurable (f := fun r : ℝ => r)
    operatorParameter_measurable continuous_id.stronglyMeasurable]
  rw [realScalarMeasure, integral_map_of_stronglyMeasurable (f := operatorParameter)
    measurable_subtype_coe operatorParameter_measurable.stronglyMeasurable]
  apply integral_congr_ae
  exact MemLp.coeFn_toLp _

/-- The complex quadratic form equals the real first moment of the positive spectral measure. -/
theorem operator_inner_spectral (D : HilbertResolvent.EnergyEmbedding H V)
    (x : D.operator.domain) :
    inner ℂ (x : H) (D.operator x) = (∫ r : ℝ, r ∂operatorScalarMeasure D x : ℝ) := by
  apply Complex.ext
  · exact operator_re_inner_spectral D x
  · have hs := D.operator_isFormalAdjoint x x
    have hc : starRingEnd ℂ (inner ℂ (x : H) (D.operator x)) =
        inner ℂ (x : H) (D.operator x) := by
      rw [inner_conj_symm]
      exact hs
    have hh := congrArg Complex.im hc
    simpa only [Complex.conj_im, Complex.ofReal_im] using (show (inner ℂ (x : H) (D.operator x)).im = 0 by
      change -(inner ℂ (x : H) (D.operator x)).im = (inner ℂ (x : H) (D.operator x)).im at hh
      linarith)

/-- The positive operator's spectral measure is supported on the nonnegative real line. -/
theorem operatorScalarMeasure_nonnegative_support (D : HilbertResolvent.EnergyEmbedding H V)
    (u : H) : operatorScalarMeasure D u (Set.Iio 0) = 0 := by
  rw [operatorScalarMeasure, Measure.map_apply operatorParameter_measurable measurableSet_Iio]
  have hsub : operatorParameter ⁻¹' Set.Iio 0 ⊆ (Set.Icc 0 1)ᶜ ∪ {0} := by
    intro t ht
    by_cases hunit : t ∈ Set.Icc 0 1
    · right
      change t = 0
      by_contra ht0
      have hpos : 0 < t := lt_of_le_of_ne hunit.1 (Ne.symm ht0)
      have hneg : t * (t⁻¹ - 1) < 0 := mul_neg_of_pos_of_neg hpos ht
      have he : t * (t⁻¹ - 1) = 1 - t := by field_simp [ht0]
      rw [he] at hneg
      linarith [hunit.2]
    · exact Or.inl hunit
  apply measure_mono_null hsub
  exact measure_union_null (resolvent_scalarMeasure_support D u)
    (realScalarMeasure_singleton_zero _ _ D.resolvent_injective u)

theorem operatorProjection_nonnegative_support (D : HilbertResolvent.EnergyEmbedding H V) :
    operatorProjection D (Set.Iio 0) measurableSet_Iio = 0 := by
  apply realProjection_eq_zero_of_scalarMeasure
  intro u
  have hz := operatorScalarMeasure_nonnegative_support D u
  rw [operatorScalarMeasure, Measure.map_apply operatorParameter_measurable measurableSet_Iio] at hz
  exact hz

end Erdos287.SpectralResolution
