module

public import Erdos287.KuznetsovRadial.BandEvaluation
public import Mathlib.Topology.Instances.RealVectorSpace

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false

namespace Erdos287.KuznetsovRadial

open MaassPoincare SpectralResolution

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma boundedBorelCalculus_congr (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g : BoundedBorelFunction (spectrum ℝ R)) (hfg : ∀ t, f t = g t) :
    boundedBorelCalculus R hR f = boundedBorelCalculus R hR g := by
  ext u
  change cyclicIsometry R hR u ((f.memLp _).toLp f) =
    cyclicIsometry R hR u ((g.memLp _).toLp g)
  congr 1
  apply Lp.ext
  filter_upwards [(f.memLp _).coeFn_toLp, (g.memLp _).coeFn_toLp] with t hf hg
  rw [hf, hg, hfg]

omit [CompleteSpace H] in
/-- Uniform scalar derivative control is a genuine operator-norm Lipschitz estimate. -/
theorem operator_lipschitzOn_of_scalar_derivative {A B : ℝ → H →L[ℂ] ℂ}
    {a b C : ℝ} (hC : 0 ≤ C)
    (hderiv : ∀ y ∈ Icc a b, ∀ u, HasDerivAt (fun t => A t u) (B y u) y)
    (hbound : ∀ y ∈ Icc a b, ∀ u, ‖B y u‖ ≤ C * ‖u‖) :
    LipschitzOnWith C.toNNReal A (Icc a b) := by
  apply LipschitzOnWith.of_dist_le'
  intro x hx z hz
  rw [dist_eq_norm, dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _))
  intro u
  have hh := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hderiv t ht u).hasDerivWithinAt) (fun t ht => hbound t ht u) hz hx
  simpa only [sub_apply, mul_assoc, mul_left_comm, mul_comm] using hh

omit [CompleteSpace H] in
/-- A continuous operator-valued candidate derivative and all genuine scalar derivatives imply
strong differentiability, by the actual Bochner fundamental theorem of calculus. -/
theorem operator_hasDerivAt_of_scalar {A B : ℝ → H →L[ℂ] ℂ}
    (hB : ContinuousOn B (Ioi 0))
    (hderiv : ∀ y, 0 < y → ∀ u, HasDerivAt (fun t => A t u) (B y u) y)
    {y : ℝ} (hy : 0 < y) : HasDerivAt A (B y) y := by
  have he : A =ᶠ[𝓝 y] (fun x => A y + ∫ t in y..x, B t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with x hx
    have hs : uIcc y x ⊆ Ioi (0 : ℝ) := fun t ht => (lt_min hy hx).trans_le ht.1
    have hi : IntervalIntegrable B volume y x := (hB.mono hs).intervalIntegrable
    apply ContinuousLinearMap.ext
    intro u
    rw [add_apply, ContinuousLinearMap.intervalIntegral_apply hi u]
    have hscont : ContinuousOn (fun t => B t u) (uIcc y x) :=
      (hB.mono hs).clm_apply continuousOn_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hderiv t (hs ht) u)
      hscont.intervalIntegrable]
    abel
  have hd := intervalIntegral.integral_hasDerivAt_right
    (IntervalIntegrable.refl : IntervalIntegrable B volume y y)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hB y hy)
    (hB.continuousAt (isOpen_Ioi.mem_nhds hy))
  exact (hd.const_add (A y)).congr_of_eventuallyEq he

end Operators

lemma surfaceBorelCalculus_congr {N : ℕ} (hN : 0 < N)
    (f g : BoundedBorelFunction ℝ) (hfg : ∀ r, f r = g r) :
    surfaceBorelCalculus hN f = surfaceBorelCalculus hN g :=
  boundedBorelCalculus_congr _ _ _ _ (fun t => hfg (operatorParameter t))

/-- The actual bounded first moment remains in its original finite spectral band. -/
lemma surface_band_firstMoment_projection {N : ℕ} (hN : 0 < N) (T : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
      (surfaceBorelCalculus hN (spectralBandMoment T) u) =
        surfaceBorelCalculus hN (spectralBandMoment T) u := by
  rw [← surfaceBorelCalculus_band]
  change (surfaceBorelCalculus hN (spectralBand T) *
    surfaceBorelCalculus hN (spectralBandMoment T)) u = _
  rw [← surfaceBorelCalculus_mul]
  apply congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S u)
  apply surfaceBorelCalculus_congr
  intro r
  by_cases hr : 0 ≤ r ∧ r ≤ T <;>
    simp [BoundedBorelFunction.mul, spectralBand, spectralBandMoment,
      BoundedBorelFunction.indicator, Set.indicator, Set.mem_Icc, hr]

lemma bandFourierPair_moment_eq {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    (bandFourierPair hN T n u).2 y =
      bandFourier hN T n (surfaceBorelCalculus hN (spectralBandMoment T) u) y := by
  have hd := (bandFourierPair_spec hN T n u).2.1.continuousOn
  have hc := (bandFourier_contDiff hN T n (surfaceBorelCalculus hN (spectralBandMoment T) u)).continuousOn
  have he : (bandFourierPair hN T n u).2 =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      bandFourier hN T n (surfaceBorelCalculus hN (spectralBandMoment T) u) := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [(bandFourierPair_spec hN T n u).2.2.2.1,
      bandFourier_rep hN T n (surfaceBorelCalculus hN (spectralBandMoment T) u)] with t ht hs ht0
    rw [surface_band_firstMoment_projection] at hs
    exact (ht ht0).symm.trans (hs ht0)
  exact Measure.eqOn_open_of_ae_eq he isOpen_Ioi hd hc hy

/-- The true second height derivative of actual finite-band Fourier packets. -/
lemma bandFourier_second_derivative {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    deriv (deriv (bandFourier hN T n u)) y =
      ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) * bandFourier hN T n u y -
        (1 / y ^ 2 : ℝ) • bandFourier hN T n (surfaceBorelCalculus hN (spectralBandMoment T) u) y := by
  have hh := (bandFourierPair_spec hN T n u).2.2.2.2 y hy
  rw [bandFourierPair_moment_eq hN T n u hy] at hh
  simpa only [bandFourier, iteratedDeriv_two_eq] using hh

/-- The actual bounded operator-valued radial source on a finite spectral band. -/
def bandSecondOperator {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (y : ℝ) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] ℂ :=
  ((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • bandValueOperator hN T n y -
    (1 / y ^ 2 : ℝ) • (bandValueOperator hN T n y).comp
      (surfaceBorelCalculus hN (spectralBandMoment T))

lemma bandSecondOperator_apply {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) {y : ℝ}
    (hy : 0 < y) (u : Lp ℂ 2 (quotientArea N)) :
    bandSecondOperator hN T n y u = deriv (deriv (bandFourier hN T n u)) y := by
  rw [bandFourier_second_derivative hN T n u hy]
  simp only [bandSecondOperator, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, bandValueOperator_apply hN T n hy, Complex.real_smul]

lemma bandValueOperator_scalar_hasDerivAt {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) (u : Lp ℂ 2 (quotientArea N)) :
    HasDerivAt (fun t => bandValueOperator hN T n t u) (bandDerivativeOperator hN T n y u) y := by
  rw [bandDerivativeOperator_apply hN T n hy]
  have he : (fun t => bandValueOperator hN T n t u) =ᶠ[𝓝 y] bandFourier hN T n u := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact bandValueOperator_apply hN T n ht u
  exact (((bandFourier_contDiff hN T n u).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt
    (by norm_num)).hasDerivAt.congr_of_eventuallyEq he

lemma bandDerivativeOperator_scalar_hasDerivAt {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) (u : Lp ℂ 2 (quotientArea N)) :
    HasDerivAt (fun t => bandDerivativeOperator hN T n t u) (bandSecondOperator hN T n y u) y := by
  rw [bandSecondOperator_apply hN T n hy]
  have he : (fun t => bandDerivativeOperator hN T n t u) =ᶠ[𝓝 y] deriv (bandFourier hN T n u) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact bandDerivativeOperator_apply hN T n ht u
  have hc := (bandFourier_contDiff hN T n u).deriv_of_isOpen isOpen_Ioi
    (by norm_num : 1 + 1 ≤ (2 : ℕ∞ω))
  exact ((hc.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt
    (by norm_num)).hasDerivAt.congr_of_eventuallyEq he

lemma bandEvaluationConstant_nonneg {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {b B : ℝ} (hb : 0 < b) (hB : 0 < B) : 0 ≤ bandEvaluationConstant N n T b B := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold bandEvaluationConstant
  positivity

lemma bandValueOperator_slab_bound {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {b B t : ℝ} (hb : 0 < b) (ht : t ∈ Icc b B)
    (u : Lp ℂ 2 (quotientArea N)) :
    ‖bandValueOperator hN T n t u‖ ≤ bandEvaluationConstant N n T b B * ‖u‖ := by
  rw [bandValueOperator_apply hN T n (hb.trans_le ht.1)]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (bandFourier_cauchy_bound hN T n u hb ht)

lemma bandDerivativeOperator_slab_bound {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {b B t : ℝ} (hb : 0 < b) (ht : t ∈ Icc b B)
    (u : Lp ℂ 2 (quotientArea N)) :
    ‖bandDerivativeOperator hN T n t u‖ ≤ bandEvaluationConstant N n T b B * ‖u‖ := by
  rw [bandDerivativeOperator_apply hN T n (hb.trans_le ht.1)]
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans (bandFourier_cauchy_bound hN T n u hb ht)

lemma bandSecondOperator_slab_bound {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {b B t : ℝ} (hb : 0 < b) (ht : t ∈ Icc b B)
    (u : Lp ℂ 2 (quotientArea N)) :
    ‖bandSecondOperator hN T n t u‖ ≤
      (((2 * Real.pi * (n : ℝ)) ^ 2 + |T| / b ^ 2) * bandEvaluationConstant N n T b B) * ‖u‖ := by
  let k : ℝ := (2 * Real.pi * (n : ℝ)) ^ 2
  let C := bandEvaluationConstant N n T b B
  let M := surfaceBorelCalculus hN (spectralBandMoment T)
  have ht0 : 0 < t := hb.trans_le ht.1
  have hB : 0 < B := hb.trans_le (ht.1.trans ht.2)
  have hC : 0 ≤ C := bandEvaluationConstant_nonneg hN T n hb hB
  have hnormM : ‖M u‖ ≤ |T| * ‖u‖ := by
    simpa only [M, spectralBandMoment, Real.coe_nnabs] using
      surfaceBorelCalculus_norm_le hN (spectralBandMoment T) u
  have h0 := bandValueOperator_slab_bound hN T n hb ht u
  have h1 := (bandValueOperator_slab_bound hN T n hb ht (M u)).trans
    (mul_le_mul_of_nonneg_left hnormM hC)
  have hq : 1 / t ^ 2 ≤ 1 / b ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hb) ((sq_le_sq₀ hb.le ht0.le).mpr ht.1)
  change ‖(k : ℝ) • (bandValueOperator hN T n t u) -
    (1 / t ^ 2 : ℝ) • (bandValueOperator hN T n t (M u))‖ ≤ _
  calc
    _ ≤ ‖(k : ℝ) • (bandValueOperator hN T n t u)‖ +
        ‖(1 / t ^ 2 : ℝ) • (bandValueOperator hN T n t (M u))‖ := norm_sub_le _ _
    _ = k * ‖bandValueOperator hN T n t u‖ +
        (1 / t ^ 2) * ‖bandValueOperator hN T n t (M u)‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (by positivity)]
    _ ≤ k * (C * ‖u‖) + (1 / b ^ 2) * (C * (|T| * ‖u‖)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left h0 (sq_nonneg _))
        (mul_le_mul hq h1 (norm_nonneg _) (by positivity))
    _ = _ := by dsimp [k, C]; ring

lemma bandValueOperator_lipschitzOn {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {b B : ℝ} (hb : 0 < b) (hB : 0 < B) :
    LipschitzOnWith (bandEvaluationConstant N n T b B).toNNReal
      (bandValueOperator hN T n) (Icc b B) :=
  operator_lipschitzOn_of_scalar_derivative (bandEvaluationConstant_nonneg hN T n hb hB)
    (fun _t ht u => bandValueOperator_scalar_hasDerivAt hN T n (hb.trans_le ht.1) u)
    (fun _t ht u => bandDerivativeOperator_slab_bound hN T n hb ht u)

lemma bandDerivativeOperator_lipschitzOn {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {b B : ℝ} (hb : 0 < b) (hB : 0 < B) :
    LipschitzOnWith
      ((((2 * Real.pi * (n : ℝ)) ^ 2 + |T| / b ^ 2) * bandEvaluationConstant N n T b B)).toNNReal
      (bandDerivativeOperator hN T n) (Icc b B) := by
  apply operator_lipschitzOn_of_scalar_derivative
    (mul_nonneg (by positivity) (bandEvaluationConstant_nonneg hN T n hb hB))
  · exact fun t ht u => bandDerivativeOperator_scalar_hasDerivAt hN T n (hb.trans_le ht.1) u
  · exact fun t ht u => bandSecondOperator_slab_bound hN T n hb ht u

lemma bandValueOperator_continuousOn {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) :
    ContinuousOn (bandValueOperator hN T n) (Ioi 0) := by
  intro y hy
  change 0 < y at hy
  have hh := (bandValueOperator_lipschitzOn hN T n
    (show 0 < y / 2 by linarith) (show 0 < y + 1 by linarith)).continuousOn
  exact (hh.continuousAt (Icc_mem_nhds (by linarith : y / 2 < y) (by linarith))).continuousWithinAt

lemma bandDerivativeOperator_continuousOn {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) :
    ContinuousOn (bandDerivativeOperator hN T n) (Ioi 0) := by
  intro y hy
  change 0 < y at hy
  have hh := (bandDerivativeOperator_lipschitzOn hN T n
    (show 0 < y / 2 by linarith) (show 0 < y + 1 by linarith)).continuousOn
  exact (hh.continuousAt (Icc_mem_nhds (by linarith : y / 2 < y) (by linarith))).continuousWithinAt

lemma bandSecondOperator_continuousOn {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) :
    ContinuousOn (bandSecondOperator hN T n) (Ioi 0) := by
  have hquot : ContinuousOn (fun y : ℝ => 1 / y ^ 2) (Ioi 0) :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun y hy => pow_ne_zero _ (ne_of_gt hy))
  have hfirst : ContinuousOn
      (fun y => ((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • bandValueOperator hN T n y) (Ioi 0) :=
    (bandValueOperator_continuousOn hN T n).const_smul (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ))
  have hcomp : ContinuousOn (fun y => (bandValueOperator hN T n y).comp
      (surfaceBorelCalculus hN (spectralBandMoment T))) (Ioi 0) :=
    (bandValueOperator_continuousOn hN T n).clm_comp continuousOn_const
  exact hfirst.sub (hquot.smul hcomp)

/-- Strong, operator-norm height differentiation of genuine Fourier evaluation. -/
theorem bandValueOperator_hasDerivAt {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (bandValueOperator hN T n) (bandDerivativeOperator hN T n y) y :=
  operator_hasDerivAt_of_scalar (bandDerivativeOperator_continuousOn hN T n)
    (fun _t ht u => bandValueOperator_scalar_hasDerivAt hN T n ht u) hy

/-- Strong, operator-norm second height differentiation with the actual first spectral moment. -/
theorem bandDerivativeOperator_hasDerivAt {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (bandDerivativeOperator hN T n) (bandSecondOperator hN T n y) y :=
  operator_hasDerivAt_of_scalar (bandSecondOperator_continuousOn hN T n)
    (fun _t ht u => bandDerivativeOperator_scalar_hasDerivAt hN T n ht u) hy

/-- The genuine Riesz identification as a bounded real-linear map. -/
def rieszRealMap (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    (H →L[ℂ] ℂ) →L[ℝ] H :=
  (InnerProductSpace.toDual ℂ H).symm.toLinearEquiv.toAddMonoidHom.toRealLinearMap
    (InnerProductSpace.toDual ℂ H).symm.continuous

/-- The genuine finite-band radial Riesz kernel is strongly differentiable in the actual quotient
Hilbert space, with the separately constructed derivative-evaluation Riesz kernel. -/
theorem bandRadialVector_hasDerivAt {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (bandRadialVector hN T n) (bandRadialDerivativeVector hN T n y) y :=
  (rieszRealMap (Lp ℂ 2 (quotientArea N))).hasFDerivAt.comp_hasDerivAt y
    (bandValueOperator_hasDerivAt hN T n hy)

/-- The finite-band radial Hilbert-space Riesz kernel satisfies the actual operator-valued radial
ODE. The spectral coefficient is the true bounded first-moment operator of the surface PVM. -/
theorem bandRadialDerivativeVector_hasDerivAt {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (bandRadialDerivativeVector hN T n)
      (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • bandRadialVector hN T n y -
        (1 / y ^ 2 : ℝ) • surfaceBorelCalculus hN (spectralBandMoment T) (bandRadialVector hN T n y)) y := by
  have hh := (rieszRealMap (Lp ℂ 2 (quotientArea N))).hasFDerivAt.comp_hasDerivAt y
    (bandDerivativeOperator_hasDerivAt hN T n hy)
  change HasDerivAt (bandRadialDerivativeVector hN T n)
    ((rieszRealMap (Lp ℂ 2 (quotientArea N))) (bandSecondOperator hN T n y)) y at hh
  have hsource :
      ((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • bandRadialVector hN T n y -
          (1 / y ^ 2 : ℝ) • surfaceBorelCalculus hN (spectralBandMoment T) (bandRadialVector hN T n y) =
        (rieszRealMap (Lp ℂ 2 (quotientArea N))) (bandSecondOperator hN T n y) := by
    apply ext_inner_right ℂ
    intro u
    have hM : IsSelfAdjoint (surfaceBorelCalculus hN (spectralBandMoment T)) :=
      boundedBorelCalculus_isSelfAdjoint _ _ _
    have hsym := hM.isSymmetric (bandRadialVector hN T n y) u
    change inner ℂ (surfaceBorelCalculus hN (spectralBandMoment T) (bandRadialVector hN T n y)) u =
      inner ℂ (bandRadialVector hN T n y) (surfaceBorelCalculus hN (spectralBandMoment T) u) at hsym
    change inner ℂ _ u = inner ℂ ((InnerProductSpace.toDual ℂ (Lp ℂ 2 (quotientArea N))).symm
      (bandSecondOperator hN T n y)) u
    rw [InnerProductSpace.toDual_symm_apply]
    simp only [inner_sub_left, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
      RCLike.conj_ofReal, hsym, bandRadialVector_inner hN T n hy,
      bandSecondOperator, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      bandValueOperator_apply hN T n hy, smul_eq_mul]
  rwa [← hsource] at hh

end Erdos287.KuznetsovRadial
