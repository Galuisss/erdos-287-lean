import Erdos287.KuznetsovRadial.KLTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Actual Kontorovich–Lebedev Abel inversion for every continuous positive compact test. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

lemma kAdditionRadius_eq_klAbel (x y θ : ℝ) :
    kAdditionRadius x y θ = Real.sqrt (klAbelDenominator x (2 * Real.cos θ) y) := by
  unfold kAdditionRadius klAbelDenominator
  rw [Real.cos_two_mul]
  congr 1
  ring

theorem klAbelSpectralIntegral_eq_physical {f : ℝ → ℂ} (hf : Continuous f)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ y, f y ≠ 0 → l ≤ y ∧ y ≤ U)
    {x θ : ℝ} (hx : 0 < x) (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    klAbelSpectralIntegral f x θ =
      Real.sin θ • klAbelPhysicalIntegral f x (2 * Real.cos θ) := by
  rw [klAbelSpectralIntegral_eq_additionKernel hf hl hcut hx hθ,
    klAbelPhysicalIntegral, smul_smul, Complex.real_smul,
    ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  have hy0 : 0 < y := hy
  have hcos := Real.cos_pos_of_mem_Ioo hθ
  have hd : 0 < klAbelDenominator x (2 * Real.cos θ) y := by
    unfold klAbelDenominator
    positivity
  rw [kAdditionRadius_eq_klAbel, Real.sq_sqrt hd.le]
  simp only [klHeightDensity, klAbelPhysicalIntegrand, Complex.real_smul, Real.sin_two_mul,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_one]
  have hdc : (klAbelDenominator x (2 * Real.cos θ) y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hπc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  <;> ring

/-- The explicit Abel parameter approaching the two open-strip boundary lines. -/
def klAbelAngle (a : ℝ) : ℝ := Real.arccos (a / 2)

lemma klAbelAngle_mem {a : ℝ} (ha : 0 < a) :
    klAbelAngle a ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  constructor
  · unfold klAbelAngle
    linarith [Real.arccos_nonneg (a / 2), Real.pi_pos]
  · exact Real.arccos_lt_pi_div_two.mpr (by positivity)

lemma twice_cos_klAbelAngle {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    2 * Real.cos (klAbelAngle a) = a := by
  rw [klAbelAngle, Real.cos_arccos (by linarith) (by linarith)]
  ring

theorem klAbelAngle_sin_tendsto :
    Tendsto (fun a : ℝ => Real.sin (klAbelAngle a)) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (fun a : ℝ => Real.sin (klAbelAngle a)) := by unfold klAbelAngle; fun_prop
  have h : Tendsto (fun a : ℝ => Real.sin (klAbelAngle a)) (𝓝[>] 0)
      (𝓝 (Real.sin (klAbelAngle 0))) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [klAbelAngle, zero_div, Real.arccos_zero, Real.sin_pi_div_two] using h

theorem kontorovich_lebedev_abel_inversion_of_bound {f : ℝ → ℂ} (hf : Continuous f)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ y, f y ≠ 0 → l ≤ y ∧ y ≤ U)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ y, ‖f y‖ ≤ C) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun a : ℝ => klAbelSpectralIntegral f x (klAbelAngle a)) (𝓝[>] 0) (𝓝 (f x)) := by
  have hpositive (y : ℝ) (hy : y ≤ 0) : f y = 0 := by
    by_contra h
    have hly := (hcut y h).1
    linarith
  have hi := klAbelAngle_sin_tendsto.smul (klAbelPhysicalIntegral_tendsto hf hpositive hC hbound hx)
  simp only [one_smul] at hi
  apply hi.congr'
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall] with a ha ha1
  rw [klAbelSpectralIntegral_eq_physical hf hl hcut hx (klAbelAngle_mem ha),
    twice_cos_klAbelAngle ha ha1.le]

/-- The concrete KL transform followed by its absolutely convergent Abel inverse recovers
every continuous test supported in a fixed positive compact height slab. -/
theorem kontorovich_lebedev_abel_inversion {f : ℝ → ℂ} (hf : Continuous f)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ y, f y ≠ 0 → l ≤ y ∧ y ≤ U)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun a : ℝ => klAbelSpectralIntegral f x (klAbelAngle a)) (𝓝[>] 0) (𝓝 (f x)) := by
  have hs : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun y hy => hcut y hy)
  obtain ⟨C, hC⟩ := hf.norm.bddAbove_range_of_hasCompactSupport hs.norm
  have hbound (y : ℝ) : ‖f y‖ ≤ C := hC (mem_range_self y)
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hbound 0)
  exact kontorovich_lebedev_abel_inversion_of_bound hf hl hcut hC0 hbound hx

end

end Erdos287.KuznetsovRadial
