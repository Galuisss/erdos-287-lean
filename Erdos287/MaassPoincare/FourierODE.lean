module

public import Erdos287.MaassPoincare.CylinderGreen
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set Filter
open scoped ContDiff Topology ComplexConjugate

noncomputable section

lemma CoordinateSmooth.coordinateDerivative_apply {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (v : ℂ) :
    CoordinateSmooth (fun z => coordinateDerivative F z v) := by
  intro z
  have hh : ContDiffAt ℝ ∞
      (fun w => fderiv ℝ (fun u => F (UpperHalfPlane.ofComplex u)) w v) (z : ℂ) :=
    ((hF z).fderiv_right (by simp)).clm_apply contDiffAt_const
  apply hh.congr_of_eventuallyEq
  filter_upwards [((isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos)] with w hw
  simp only [coordinateDerivative, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

lemma CoordinateSmooth.verticalDerivative {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) : CoordinateSmooth (verticalDerivative F) :=
  hF.coordinateDerivative_apply Complex.I

lemma CoordinateSmooth.horizontalDerivative {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) : CoordinateSmooth (horizontalDerivative F) :=
  hF.coordinateDerivative_apply 1

lemma heightFourierIntegrand_continuous {F : UpperHalfPlane → ℂ} (hF : Continuous F)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) := by
  have he : (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩)) =
      fun x => F (horocyclePoint x y hy) := by
    funext x
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hy]
    rfl
  change Continuous ((fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩)) * phase (-n))
  rw [he]
  exact (hF.comp (horocyclePoint_continuous hy)).mul (phase_continuous _)

/-- Differentiation of the genuine Fourier integral. The dominating constant comes from the
actual continuous vertical derivative on a compact positive-height rectangle. -/
lemma heightFourierCoefficient_hasDerivAt {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (heightFourierCoefficient F n)
      (heightFourierCoefficient (verticalDerivative F) n y) y := by
  let a := y / 2
  let B := y + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : Icc a B ∈ 𝓝 y := Icc_mem_nhds (by dsimp [a]; linarith) (by dsimp [B]; linarith)
  have hcont : Continuous (fun z : UpperHalfPlane =>
      verticalDerivative F z * phase (-n) z.re) :=
    hF.verticalDerivative_continuous.mul ((phase_continuous _).comp UpperHalfPlane.continuous_re)
  obtain ⟨C, hC⟩ := (isCompact_heightBox ha B).bddAbove_image hcont.norm.continuousOn
  have hpos {t : ℝ} (ht : t ∈ Icc a B) : 0 < t := ha.trans_le ht.1
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (F := fun t x => F (UpperHalfPlane.ofComplex ⟨x, t⟩) * phase (-n) x)
    (F' := fun t x => verticalDerivative F (UpperHalfPlane.ofComplex ⟨x, t⟩) * phase (-n) x)
    (bound := fun _ => C) hs
    (by filter_upwards [hs] with t ht; exact (heightFourierIntegrand_continuous hF.continuous n (hpos ht)).aestronglyMeasurable)
    ((heightFourierIntegrand_continuous hF.continuous n hy).integrableOn_Ioc)
    ((heightFourierIntegrand_continuous hF.verticalDerivative_continuous n hy).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      intro t ht
      have hz : UpperHalfPlane.ofComplex (⟨x, t⟩ : ℂ) ∈ heightBox a B := by
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hpos ht)]
        exact ⟨⟨hx.1.le, hx.2⟩, ht⟩
      have hh := hC (mem_image_of_mem _ hz)
      simpa only [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, t⟩ : ℂ)) (hpos ht)] using! hh)
    (integrableOn_const (by simp))
    (by
      filter_upwards [] with x
      intro t ht
      rw [verticalDerivative_eq_deriv hF x t (hpos ht)]
      exact ((hF.vertical x t (hpos ht)).differentiableAt (by simp)).hasDerivAt.mul_const _)
  change HasDerivAt (fun t => ∫ x in (0 : ℝ)..1,
      F (UpperHalfPlane.ofComplex ⟨x, t⟩) * phase (-n) x)
    (∫ x in (0 : ℝ)..1, verticalDerivative F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) y
  simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hd.2

lemma heightFourierCoefficient_deriv {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    deriv (heightFourierCoefficient F n) y =
      heightFourierCoefficient (verticalDerivative F) n y :=
  (heightFourierCoefficient_hasDerivAt hF n hy).deriv

/-- The true horocycle coefficients of a coordinate-smooth function are smooth at positive heights. -/
lemma heightFourierCoefficient_contDiffOn {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (n : ℤ) : ContDiffOn ℝ ∞ (heightFourierCoefficient F n) (Ioi 0) := by
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing F with
  | zero =>
    apply contDiffOn_zero.mpr
    intro y hy
    exact (heightFourierCoefficient_hasDerivAt hF n hy).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one]
    apply (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
    refine ⟨fun y hy => (heightFourierCoefficient_hasDerivAt hF n hy).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih hF.verticalDerivative).congr fun y hy => heightFourierCoefficient_deriv hF n hy

lemma verticalDerivative_vertical_eq_second {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (z : UpperHalfPlane) :
    verticalDerivative (verticalDerivative F) z = verticalSecond F z := by
  have he : (fun y : ℝ => verticalDerivative F (UpperHalfPlane.ofComplex ⟨z.re, y⟩)) =ᶠ[𝓝 z.im]
      deriv (fun y : ℝ => F (UpperHalfPlane.ofComplex ⟨z.re, y⟩)) := by
    filter_upwards [isOpen_Ioi.mem_nhds z.im_pos] with y hy
    exact verticalDerivative_eq_deriv hF z.re y hy
  have hh := verticalDerivative_eq_deriv hF.verticalDerivative z.re z.im z.im_pos
  change verticalDerivative (verticalDerivative F) (UpperHalfPlane.ofComplex (z : ℂ)) = _ at hh
  rw [UpperHalfPlane.ofComplex_apply] at hh
  rw [hh, he.deriv_eq]
  simp only [verticalSecond, iteratedDeriv_two_eq]

lemma heightFourierCoefficient_secondDeriv {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv 2 (heightFourierCoefficient F n) y =
      heightFourierCoefficient (verticalSecond F) n y := by
  have he : deriv (heightFourierCoefficient F n) =ᶠ[𝓝 y]
      heightFourierCoefficient (verticalDerivative F) n := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact heightFourierCoefficient_deriv hF n ht
  rw [iteratedDeriv_two_eq, he.deriv_eq,
    heightFourierCoefficient_deriv hF.verticalDerivative n hy]
  congr 1
  funext z
  exact verticalDerivative_vertical_eq_second hF z

lemma smoothL2Domain_horizontal_periodic {N : ℕ} (F : smoothL2Domain N)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    F.val (UpperHalfPlane.ofComplex ⟨x + 1, y⟩) =
      F.val (UpperHalfPlane.ofComplex ⟨x, y⟩) := by
  have hh := F.property.1 (gammaEffectiveProjection N (translation N 1)) (horocyclePoint x y hy)
  rw [gammaEffectiveProjection_smul] at hh
  change F.val ((ModularGroup.T ^ (1 : ℤ)) • horocyclePoint x y hy) = _ at hh
  rw [UpperHalfPlane.modular_T_zpow_smul, ← horocyclePoint_add_int] at hh
  simpa only [Int.cast_one, UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x + 1, y⟩ : ℂ)) hy,
    UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy] using! hh

lemma integral_deriv_mul_phase {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hperiod : ψ 1 = ψ 0) (n : ℤ) :
    (∫ x in (0 : ℝ)..1, deriv ψ x * phase n x) =
      -((n : ℂ) * (2 * Real.pi * Complex.I)) * (∫ x in (0 : ℝ)..1, ψ x * phase n x) := by
  have hdψ := (contDiff_infty_iff_deriv.mp hψ).2
  have hdφ := (contDiff_infty_iff_deriv.mp (phase_contDiff n)).2
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := phase n) (u' := deriv (phase n)) (v := ψ) (v' := deriv ψ)
    (phase_continuous n).continuousOn hψ.continuous.continuousOn
    (fun x _ => ((phase_contDiff n).differentiable (by simp) x).hasDerivAt)
    (fun x _ => (hψ.differentiable (by simp) x).hasDerivAt)
    (hdφ.continuous.intervalIntegrable 0 1) (hdψ.continuous.intervalIntegrable 0 1)
  have he : (fun x : ℝ => deriv (phase n) x * ψ x) =
      fun x => ((n : ℂ) * (2 * Real.pi * Complex.I)) * (ψ x * phase n x) := by
    funext x
    rw [(phase_hasDerivAt n x).deriv]
    ring
  rw [he, intervalIntegral.integral_const_mul, phase_one, phase_zero, hperiod] at hh
  simpa only [one_mul, sub_self, zero_sub, neg_mul, mul_comm] using hh

lemma integral_second_mul_phase {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hperiod : ∀ x, ψ (x + 1) = ψ x) (n : ℤ) :
    (∫ x in (0 : ℝ)..1, iteratedDeriv 2 ψ x * phase n x) =
      -(((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) * (∫ x in (0 : ℝ)..1, ψ x * phase n x) := by
  have he : (fun x => ψ (x + 1)) = ψ := funext hperiod
  have hp : deriv ψ 1 = deriv ψ 0 := by
    have hh := congrArg (fun f : ℝ → ℂ => deriv f 0) he
    simpa only [deriv_comp_add_const, zero_add] using hh
  simp_rw [iteratedDeriv_two_eq]
  rw [integral_deriv_mul_phase (contDiff_infty_iff_deriv.mp hψ).2 hp n,
    integral_deriv_mul_phase hψ (by simpa only [zero_add] using hperiod 0) n]
  simp only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Two horizontal integrations by parts, with both periodic boundary terms supplied by Γ₀. -/
lemma heightFourierCoefficient_horizontalSecond {N : ℕ} (F : smoothL2Domain N)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (horizontalSecond F.val) n y =
      -(((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) * heightFourierCoefficient F.val n y := by
  have hh := integral_second_mul_phase (F.property.2.1.horizontal y hy)
    (smoothL2Domain_horizontal_periodic F hy) (-n)
  unfold heightFourierCoefficient
  convert hh using 1
  · apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    rfl
  · simp only [Int.cast_neg, mul_neg, neg_sq]

lemma CoordinateSmooth.verticalSecond_continuous {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) : Continuous (verticalSecond F) := by
  have he : verticalSecond F = Erdos287.MaassPoincare.verticalDerivative (Erdos287.MaassPoincare.verticalDerivative F) :=
    funext (fun z => (verticalDerivative_vertical_eq_second hF z).symm)
  rw [he]
  exact hF.verticalDerivative.verticalDerivative_continuous

lemma horizontalSecond_integrand_continuous {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ => horizontalSecond F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) := by
  have he : (fun x : ℝ => horizontalSecond F (UpperHalfPlane.ofComplex ⟨x, y⟩)) =
      iteratedDeriv 2 (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩)) := by
    funext x
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    rfl
  change Continuous ((fun x : ℝ => horizontalSecond F (UpperHalfPlane.ofComplex ⟨x, y⟩)) * phase (-n))
  rw [he]
  exact (contDiff_iteratedDeriv_two (hF.horizontal y hy)).continuous.mul (phase_continuous _)

/-- The actual positive Laplacian induces the usual one-dimensional Fourier height operator. -/
lemma heightFourierCoefficient_laplacian {N : ℕ} (F : smoothL2Domain N)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (hyperbolicLaplacian F.val) n y =
      (y ^ 2 : ℝ) • ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) •
        heightFourierCoefficient F.val n y) - iteratedDeriv 2 (heightFourierCoefficient F.val n) y) := by
  have hiH := (horizontalSecond_integrand_continuous F.property.2.1 n hy).intervalIntegrable (μ := volume) 0 1
  have hiV := (heightFourierIntegrand_continuous F.property.2.1.verticalSecond_continuous n hy).intervalIntegrable (μ := volume) 0 1
  have he (x : ℝ) : hyperbolicLaplacian F.val (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x =
      (-(y ^ 2) : ℝ) • (horizontalSecond F.val (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x +
        verticalSecond F.val (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) := by
    rw [hyperbolicLaplacian, UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    change (-(y ^ 2) : ℝ) • (_ + _) * phase (-n) x = (-(y ^ 2) : ℝ) • (_ + _)
    simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow]
    ring
  change (∫ x in (0 : ℝ)..1, hyperbolicLaplacian F.val (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) = _
  simp_rw [he]
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_add hiH hiV]
  change (-(y ^ 2) : ℝ) • (heightFourierCoefficient (horizontalSecond F.val) n y +
      heightFourierCoefficient (verticalSecond F.val) n y) = _
  rw [heightFourierCoefficient_horizontalSecond F n hy,
    ← heightFourierCoefficient_secondDeriv F.property.2.1 n hy]
  simp only [Complex.real_smul, Complex.ofReal_neg]
  ring

/-- The genuine horocycle Fourier coefficient of an actual smooth Γ₀ Laplace eigenfunction
satisfies the classical second-order ODE at every positive height. -/
theorem heightFourierCoefficient_eigen_ode {N : ℕ} (F : smoothL2Domain N)
    {eigenvalue : ℝ} (hEigen : ∀ z, hyperbolicLaplacian F.val z = (eigenvalue : ℂ) * F.val z)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    (y ^ 2 : ℝ) • iteratedDeriv 2 (heightFourierCoefficient F.val n) y +
      (eigenvalue - (2 * Real.pi * (n : ℝ)) ^ 2 * y ^ 2 : ℝ) • heightFourierCoefficient F.val n y = 0 := by
  have hL := heightFourierCoefficient_laplacian F n hy
  have he : heightFourierCoefficient (hyperbolicLaplacian F.val) n y =
      (eigenvalue : ℂ) * heightFourierCoefficient F.val n y := by
    simp only [heightFourierCoefficient, hEigen, mul_assoc, intervalIntegral.integral_const_mul]
  rw [he] at hL
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow] at hL ⊢
  linear_combination hL

end

end Erdos287.MaassPoincare
