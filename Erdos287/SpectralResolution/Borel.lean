module

public import Erdos287.SpectralResolution.Cyclic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.CStarAlgebra.Projection

@[expose] public section

noncomputable section

open scoped InnerProductSpace CompactlySupported NNReal ENNReal
open MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Erdos287.SpectralResolution

section MeasureInclusion
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [CompactSpace K] {μ ν : Measure K} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Restriction of scalar `L²` along domination of finite measures. -/
def measureInclusion (hμν : μ ≤ ν) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by norm_num) (by simpa using hμν)

theorem measureInclusion_coeFn (hμν : μ ≤ ν) (f : Lp ℝ 2 ν) :
    measureInclusion hμν f =ᵐ[μ] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f

@[simp] theorem measureInclusion_continuous (hμν : μ ≤ ν) (f : C(K, ℝ)) :
    measureInclusion hμν (ContinuousMap.toLp 2 ν ℝ f) = ContinuousMap.toLp 2 μ ℝ f := by
  apply Lp.ext
  exact (measureInclusion_coeFn hμν _).trans <|
    ((ContinuousMap.coeFn_toLp ν f).filter_mono (ae_mono hμν)).trans
      (ContinuousMap.coeFn_toLp μ f).symm

@[simp] theorem measureInclusion_indicator (hμν : μ ≤ ν) (s : Set K) (hs : MeasurableSet s) :
    measureInclusion hμν (indicatorConstLp (μ := ν) 2 hs (measure_ne_top _ _) (1 : ℝ)) =
      indicatorConstLp (μ := μ) 2 hs (measure_ne_top _ _) (1 : ℝ) := by
  apply Lp.ext
  exact (measureInclusion_coeFn hμν _).trans <|
    (indicatorConstLp_coeFn.filter_mono (ae_mono hμν)).trans indicatorConstLp_coeFn.symm

end MeasureInclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A cyclic representation, expressed on any finite measure dominating its scalar measure. -/
def dominatingOrbit (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    {ν : Measure (spectrum ℝ R)} [IsFiniteMeasure ν] (hu : scalarMeasure R hR u ≤ ν) :
    Lp ℝ 2 ν →L[ℝ] H :=
  (cyclicIsometry R hR u).toContinuousLinearMap.comp (measureInclusion hu)

@[simp] theorem dominatingOrbit_continuous (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    {ν : Measure (spectrum ℝ R)} [IsFiniteMeasure ν] (hu : scalarMeasure R hR u ≤ ν)
    (f : C(spectrum ℝ R, ℝ)) :
    dominatingOrbit R hR u hu (ContinuousMap.toLp 2 ν ℝ f) = cfcHom hR f u := by
  simp [dominatingOrbit]

/-- The spectral truncation of a vector by a measurable subset of the spectrum. -/
def spectralValue (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H) : H :=
  cyclicIsometry R hR u (indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℝ))

@[simp] theorem dominatingOrbit_indicator (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    {ν : Measure (spectrum ℝ R)} [IsFiniteMeasure ν] (hu : scalarMeasure R hR u ≤ ν)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) :
    dominatingOrbit R hR u hu (indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℝ)) =
      spectralValue R hR s hs u := by
  simp [dominatingOrbit, spectralValue]

/-- Comparisons between cyclic representations can be checked on continuous functions. -/
theorem dominatingOrbit_add (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u v : H)
    {ν : Measure (spectrum ℝ R)} [IsFiniteMeasure ν]
    (hu : scalarMeasure R hR u ≤ ν) (hv : scalarMeasure R hR v ≤ ν)
    (huv : scalarMeasure R hR (u + v) ≤ ν) :
    dominatingOrbit R hR (u + v) huv = dominatingOrbit R hR u hu + dominatingOrbit R hR v hv := by
  apply DFunLike.ext
  have heq : (dominatingOrbit R hR (u + v) huv : Lp ℝ 2 ν → H) =
      (dominatingOrbit R hR u hu + dominatingOrbit R hR v hv : Lp ℝ 2 ν → H) := by
    apply (ContinuousMap.toLp_denseRange ℝ ν ℝ (p := 2) (by norm_num)).equalizer
    · exact (dominatingOrbit R hR (u + v) huv).continuous
    · exact (dominatingOrbit R hR u hu + dominatingOrbit R hR v hv).continuous
    · funext f
      simp only [Function.comp_apply, dominatingOrbit_continuous, Pi.add_apply, map_add]
  exact congrFun heq

theorem spectralValue_add (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u v : H) :
    spectralValue R hR s hs (u + v) = spectralValue R hR s hs u + spectralValue R hR s hs v := by
  let ν := scalarMeasure R hR u + scalarMeasure R hR v + scalarMeasure R hR (u + v)
  have hu : scalarMeasure R hR u ≤ ν := le_trans (le_add_of_nonneg_right (by exact bot_le))
    (le_add_of_nonneg_right (by exact bot_le))
  have hv : scalarMeasure R hR v ≤ ν := le_trans (le_add_of_nonneg_left (by exact bot_le))
    (le_add_of_nonneg_right (by exact bot_le))
  have huv : scalarMeasure R hR (u + v) ≤ ν := le_add_of_nonneg_left (by exact bot_le)
  have he := congrArg (fun T : Lp ℝ 2 ν →L[ℝ] H =>
    T (indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℝ)))
    (dominatingOrbit_add R hR u v hu hv huv)
  simpa only [dominatingOrbit_indicator, add_apply] using he

theorem dominatingOrbit_smul (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (a : ℂ) (u : H)
    {ν : Measure (spectrum ℝ R)} [IsFiniteMeasure ν]
    (hu : scalarMeasure R hR u ≤ ν) (hau : scalarMeasure R hR (a • u) ≤ ν) :
    dominatingOrbit R hR (a • u) hau = a • dominatingOrbit R hR u hu := by
  apply DFunLike.ext
  have heq : (dominatingOrbit R hR (a • u) hau : Lp ℝ 2 ν → H) =
      (a • dominatingOrbit R hR u hu : Lp ℝ 2 ν → H) := by
    apply (ContinuousMap.toLp_denseRange ℝ ν ℝ (p := 2) (by norm_num)).equalizer
    · exact (dominatingOrbit R hR (a • u) hau).continuous
    · exact (a • dominatingOrbit R hR u hu).continuous
    · funext f
      simp only [Function.comp_apply, dominatingOrbit_continuous, Pi.smul_apply, map_smul]
  exact congrFun heq

theorem spectralValue_smul (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (a : ℂ) (u : H) :
    spectralValue R hR s hs (a • u) = a • spectralValue R hR s hs u := by
  let ν := scalarMeasure R hR u + scalarMeasure R hR (a • u)
  have hu : scalarMeasure R hR u ≤ ν := le_add_of_nonneg_right (by exact bot_le)
  have hau : scalarMeasure R hR (a • u) ≤ ν := le_add_of_nonneg_left (by exact bot_le)
  have he := congrArg (fun T : Lp ℝ 2 ν →L[ℝ] H =>
    T (indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℝ)))
    (dominatingOrbit_smul R hR a u hu hau)
  simpa only [dominatingOrbit_indicator, smul_apply] using he

theorem spectralValue_norm_sq (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H) :
    ‖spectralValue R hR s hs u‖ ^ 2 = (scalarMeasure R hR u).real s := by
  rw [spectralValue, LinearIsometry.norm_map, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp only [norm_one, one_mul, ENNReal.toReal_ofNat]
  rw [show (1 / (2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (measureReal_nonneg)]

theorem spectralValue_norm_le (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H) :
    ‖spectralValue R hR s hs u‖ ≤ ‖u‖ := by
  have hm := measureReal_mono (μ := scalarMeasure R hR u) (Set.subset_univ s)
  rw [scalarMeasure_mass, ← spectralValue_norm_sq R hR s hs u] at hm
  nlinarith [norm_nonneg (spectralValue R hR s hs u), norm_nonneg u]

/-- The bounded complex linear spectral operator constructed from Borel indicators. -/
def spectralProjection (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := spectralValue R hR s hs
      map_add' := spectralValue_add R hR s hs
      map_smul' := spectralValue_smul R hR s hs }
    1 (fun u => by simpa using spectralValue_norm_le R hR s hs u)

@[simp] theorem spectralProjection_apply (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H) :
    spectralProjection R hR s hs u = spectralValue R hR s hs u := rfl

theorem dominatingOrbit_inner (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u v : H)
    {ν : Measure (spectrum ℝ R)} [IsFiniteMeasure ν]
    (hu : scalarMeasure R hR u ≤ ν) (hv : scalarMeasure R hR v ≤ ν) (f : Lp ℝ 2 ν) :
    inner ℂ (dominatingOrbit R hR u hu f) v = inner ℂ u (dominatingOrbit R hR v hv f) := by
  have heq : (fun f : Lp ℝ 2 ν => inner ℂ (dominatingOrbit R hR u hu f) v) =
      (fun f : Lp ℝ 2 ν => inner ℂ u (dominatingOrbit R hR v hv f)) := by
    apply (ContinuousMap.toLp_denseRange ℝ ν ℝ (p := 2) (by norm_num)).equalizer
    · exact (dominatingOrbit R hR u hu).continuous.inner continuous_const
    · exact continuous_const.inner (dominatingOrbit R hR v hv).continuous
    · funext g
      simp only [Function.comp_apply, dominatingOrbit_continuous]
      exact (real_cfcHom_isSelfAdjoint R hR g).isSymmetric u v
  exact congrFun heq f

theorem spectralProjection_isSelfAdjoint (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) :
    IsSelfAdjoint (spectralProjection R hR s hs) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  let ν := scalarMeasure R hR u + scalarMeasure R hR v
  have hu : scalarMeasure R hR u ≤ ν := le_add_of_nonneg_right (by exact bot_le)
  have hv : scalarMeasure R hR v ≤ ν := le_add_of_nonneg_left (by exact bot_le)
  have hi := dominatingOrbit_inner R hR u v hu hv
    (indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℝ))
  change inner ℂ (spectralValue R hR s hs u) v = inner ℂ u (spectralValue R hR s hs v)
  simpa only [dominatingOrbit_indicator] using hi

/-- The quadratic scalar measure is the diagonal matrix coefficient of the spectral operator. -/
theorem spectralProjection_re_inner (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H) :
    (inner ℂ u (spectralProjection R hR s hs u)).re = (scalarMeasure R hR u).real s := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let e := cyclicIsometry R hR u
  let oneLp := ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ (1 : C(spectrum ℝ R, ℝ))
  let indLp := indicatorConstLp (μ := scalarMeasure R hR u) 2 hs (measure_ne_top _ _) (1 : ℝ)
  have h1 : e oneLp = u := by simp [e, oneLp]
  have hi := e.inner_map_map oneLp indLp
  rw [h1, real_inner_eq_re_inner] at hi
  change (inner ℂ u (spectralProjection R hR s hs u)).re = inner ℝ oneLp indLp at hi
  rw [hi, L2.inner_def]
  calc
    (∫ t, inner ℝ (oneLp t) (indLp t) ∂scalarMeasure R hR u) =
        ∫ t, s.indicator (fun _ => (1 : ℝ)) t ∂scalarMeasure R hR u := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (scalarMeasure R hR u)
        (1 : C(spectrum ℝ R, ℝ)),
        (indicatorConstLp_coeFn (μ := scalarMeasure R hR u) (p := 2)
          (hs := hs) (hμs := measure_ne_top _ _) (c := (1 : ℝ)))] with t ht1 hti
      simp only [Real.inner_apply]
      rw [show oneLp t = 1 from ht1, show indLp t = s.indicator (fun _ => (1 : ℝ)) t from hti,
        one_mul]
    _ = _ := integral_indicator_one hs

theorem spectralProjection_inner (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H) :
    inner ℂ u (spectralProjection R hR s hs u) = ((scalarMeasure R hR u).real s : ℂ) := by
  apply Complex.ext
  · exact spectralProjection_re_inner R hR s hs u
  · exact (spectralProjection_isSelfAdjoint R hR s hs).isSymmetric.im_inner_self_apply u

/-- The Borel operator is an orthogonal projection. -/
theorem spectralProjection_isIdempotent (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) :
    IsIdempotentElem (spectralProjection R hR s hs) := by
  let P := spectralProjection R hR s hs
  have hP := spectralProjection_isSelfAdjoint R hR s hs
  change P * P = P
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro u
  change inner ℂ (P (P u)) u = inner ℂ (P u) u
  have h₁ : inner ℂ (P (P u)) u = inner ℂ (P u) (P u) := hP.isSymmetric (P u) u
  have h₂ : inner ℂ (P u) u = inner ℂ u (P u) := hP.isSymmetric u u
  rw [h₁, h₂]
  rw [spectralProjection_inner R hR s hs u]
  have hn := spectralValue_norm_sq R hR s hs u
  change ‖P u‖ ^ 2 = (scalarMeasure R hR u).real s at hn
  rw [inner_self_eq_norm_sq_to_K]
  change (‖P u‖ : ℂ) ^ 2 = _
  exact_mod_cast hn

theorem spectralProjection_isStarProjection (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) :
    IsStarProjection (spectralProjection R hR s hs) :=
  ⟨spectralProjection_isIdempotent R hR s hs, spectralProjection_isSelfAdjoint R hR s hs⟩

theorem spectralProjection_empty (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) :
    spectralProjection R hR ∅ MeasurableSet.empty = 0 := by
  ext u
  simp [spectralProjection, spectralValue, indicatorConstLp_empty]

theorem spectralProjection_univ (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) :
    spectralProjection R hR Set.univ MeasurableSet.univ = 1 := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro u
  change inner ℂ (spectralProjection R hR Set.univ MeasurableSet.univ u) u = inner ℂ u u
  have hsym : inner ℂ (spectralProjection R hR Set.univ MeasurableSet.univ u) u =
      inner ℂ u (spectralProjection R hR Set.univ MeasurableSet.univ u) :=
    (spectralProjection_isSelfAdjoint R hR Set.univ MeasurableSet.univ).isSymmetric u u
  rw [hsym, spectralProjection_inner, scalarMeasure_mass, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

theorem spectralProjection_disjoint_union (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s t : Set (spectrum ℝ R)) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : Disjoint s t) :
    spectralProjection R hR (s ∪ t) (hs.union ht) =
      spectralProjection R hR s hs + spectralProjection R hR t ht := by
  ext u
  change cyclicIsometry R hR u (indicatorConstLp 2 (hs.union ht) _ (1 : ℝ)) =
    cyclicIsometry R hR u (indicatorConstLp 2 hs _ (1 : ℝ)) +
      cyclicIsometry R hR u (indicatorConstLp 2 ht _ (1 : ℝ))
  rw [indicatorConstLp_disjoint_union hs ht (measure_ne_top _ _) (measure_ne_top _ _) hst,
    map_add]

theorem spectralProjection_re_inner_left (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H) :
    (inner ℂ (spectralProjection R hR s hs u) u).re = (scalarMeasure R hR u).real s :=
  (congrArg Complex.re ((spectralProjection_isSelfAdjoint R hR s hs).isSymmetric u u)).trans
    (spectralProjection_re_inner R hR s hs u)

theorem spectralProjection_mono (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s t : Set (spectrum ℝ R)) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s ⊆ t) : spectralProjection R hR s hs ≤ spectralProjection R hR t ht := by
  apply ContinuousLinearMap.le_def.mpr
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨(spectralProjection_isSelfAdjoint R hR t ht).sub
    (spectralProjection_isSelfAdjoint R hR s hs), ?_⟩
  intro u
  change 0 ≤ (inner ℂ (spectralProjection R hR t ht u - spectralProjection R hR s hs u) u).re
  rw [inner_sub_left, Complex.sub_re,
    spectralProjection_re_inner_left, spectralProjection_re_inner_left, sub_nonneg]
  exact measureReal_mono hst

theorem spectralProjection_mul_of_subset (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s t : Set (spectrum ℝ R)) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s ⊆ t) :
    spectralProjection R hR s hs * spectralProjection R hR t ht = spectralProjection R hR s hs :=
  ((spectralProjection_isStarProjection R hR s hs).le_iff_mul_eq_left
    (spectralProjection_isStarProjection R hR t ht)).mp (spectralProjection_mono R hR s t hs ht hst)

theorem spectralProjection_mul_of_disjoint (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s t : Set (spectrum ℝ R)) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : Disjoint s t) :
    spectralProjection R hR s hs * spectralProjection R hR t ht = 0 := by
  have hc : spectralProjection R hR t ht + spectralProjection R hR tᶜ ht.compl = 1 := by
    have he := spectralProjection_disjoint_union R hR t tᶜ ht ht.compl disjoint_compl_right
    simpa only [Set.union_compl_self, spectralProjection_univ] using he.symm
  have hsub : s ⊆ tᶜ := Set.disjoint_left.mp hst
  have hm := spectralProjection_mul_of_subset R hR s tᶜ hs ht.compl hsub
  have hi := congrArg (fun T : H →L[ℂ] H => spectralProjection R hR s hs * T) hc
  rw [mul_add, hm, mul_one] at hi
  exact add_right_cancel (hi.trans (zero_add _).symm)

/-- Multiplication of the spectral projections agrees with intersection of Borel sets. -/
theorem spectralProjection_inter (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s t : Set (spectrum ℝ R)) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    spectralProjection R hR (s ∩ t) (hs.inter ht) =
      spectralProjection R hR s hs * spectralProjection R hR t ht := by
  have hu : spectralProjection R hR s hs =
      spectralProjection R hR (s ∩ t) (hs.inter ht) +
        spectralProjection R hR (s \ t) (hs.diff ht) := by
    have he := spectralProjection_disjoint_union R hR (s ∩ t) (s \ t) (hs.inter ht) (hs.diff ht)
      (Set.disjoint_left.mpr (by intro x hx hxt; exact hxt.2 hx.2))
    simpa only [Set.inter_union_sdiff] using he
  rw [hu, add_mul, spectralProjection_mul_of_subset R hR (s ∩ t) t
    (hs.inter ht) ht Set.inter_subset_right,
    spectralProjection_mul_of_disjoint R hR (s \ t) t (hs.diff ht) ht
      (Set.disjoint_left.mpr (by intro x hx hxt; exact hx.2 hxt)), add_zero]

end Erdos287.SpectralResolution
