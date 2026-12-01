import Erdos287.ClassicalDI.KernelData.Integrals.DerivativeBounds
import Erdos287.ClassicalDI.KernelData.Integrals.Symmetry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! One-dimensional BFM primitives for the actual smooth grid kernel. -/

namespace Erdos287.ClassicalDI.KernelData.Coefficients

noncomputable section

variable [Profile]

open MeasureTheory Set Filter
open Erdos287.KernelIntegrals
open scoped Topology ContDiff

def gridFactor (j : ℕ) (y : ℝ) : ℝ := Integrals.xi j y * g y

def negativeCutoff (h t : ℝ) : ℝ := Integrals.chi (-4 * t / h - 1)

theorem negativeCutoff_contDiff (h : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (negativeCutoff h) := by
  exact Integrals.chi_contDiff.comp (by fun_prop)

theorem negativeCutoff_eq_one {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    negativeCutoff h t = 1 := by
  apply Integrals.chi_eq_one
  have : 0 ≤ t / h := div_nonneg ht hh.le
  rw [mul_div_assoc]
  linarith

theorem negativeCutoff_eq_zero {h t : ℝ} (hh : 0 < h) (ht : t ≤ -h / 2) :
    negativeCutoff h t = 0 := by
  apply Integrals.chi_eq_zero
  apply (le_sub_iff_add_le).mpr
  apply (le_div_iff₀ hh).mpr
  nlinarith

/-- The left cutoff removes the pole of the rational grid profile. -/
def extendedFactor (h : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  negativeCutoff h t * gridFactor j (t / h)

theorem extendedFactor_eq_zero_left {h : ℝ} (hh : 0 < h) (j : ℕ)
    {t : ℝ} (ht : t ≤ -h / 2) : extendedFactor h j t = 0 := by
  simp [extendedFactor, negativeCutoff_eq_zero hh ht]

theorem extendedFactor_eq_gridFactor {h : ℝ} (hh : 0 < h) (j : ℕ)
    {t : ℝ} (ht : 0 ≤ t) : extendedFactor h j t = gridFactor j (t / h) := by
  simp [extendedFactor, negativeCutoff_eq_one hh ht]

theorem extendedFactor_eq_zero_right {h : ℝ} (hh : 0 < h) (j : ℕ)
    {t : ℝ} (ht : h * (j + 1) ≤ t) : extendedFactor h j t = 0 := by
  have hy : (j : ℝ) + 1 ≤ t / h := (le_div_iff₀ hh).mpr (by simpa [mul_comm] using ht)
  simp [extendedFactor, gridFactor, Integrals.xi_eq_zero_of_upper j hy]

theorem extendedFactor_contDiff {h : ℝ} (hh : 0 < h) (j : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (extendedFactor h j) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : -3 * h / 4 < t
  · have hne : 1 + t / h ≠ 0 := by
      have : -(3 / 4 : ℝ) < t / h := (lt_div_iff₀ hh).mpr (by linarith)
      linarith
    apply (negativeCutoff_contDiff h).contDiffAt.mul
    apply ((Integrals.xi_contDiff j).contDiffAt.comp t (by fun_prop : ContDiffAt ℝ n (fun x : ℝ ↦ x / h) t)).mul
    exact contDiffAt_const.div (by fun_prop) hne
  · have ht' : t < -h / 2 := by linarith
    have heq : extendedFactor h j =ᶠ[𝓝 t] (fun _ ↦ 0) := by
      filter_upwards [Iio_mem_nhds ht'] with x hx
      exact extendedFactor_eq_zero_left hh j hx.le
    exact contDiffAt_const.congr_of_eventuallyEq heq

theorem extendedFactor_nonneg {h : ℝ} (hh : 0 < h) (j : ℕ) (t : ℝ) :
    0 ≤ extendedFactor h j t := by
  by_cases ht : t ≤ -h / 2
  · rw [extendedFactor_eq_zero_left hh j ht]
  · have hy : -(1 / 2 : ℝ) < t / h := (lt_div_iff₀ hh).mpr (by linarith)
    exact mul_nonneg (Integrals.chi_nonneg _) (mul_nonneg (Integrals.xi_nonneg _ _)
      (div_nonneg zero_le_one (by linarith : 0 ≤ 1 + t / h)))

theorem extendedFactor_hasCompactSupport {h : ℝ} (hh : 0 < h) (j : ℕ) :
    HasCompactSupport (extendedFactor h j) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -h / 2) (b := h * (j + 1)))
  intro t ht
  simp only [mem_Icc, not_and_or, not_le] at ht
  rcases ht with ht | ht
  · exact extendedFactor_eq_zero_left hh j ht.le
  · exact extendedFactor_eq_zero_right hh j ht.le

/-- A global smooth antiderivative, constant to the left of the factor's support. -/
def primitive (h : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∫ u in t..h * (j + 1), extendedFactor h j u

theorem primitive_hasDerivAt {h : ℝ} (hh : 0 < h) (j : ℕ) (t : ℝ) :
    HasDerivAt (primitive h j) (-extendedFactor h j t) t := by
  have hc := (extendedFactor_contDiff hh j (n := 0)).continuous
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem primitive_contDiff {h : ℝ} (hh : 0 < h) (j : ℕ) :
    ContDiff ℝ ∞ (primitive h j) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t ↦ (primitive_hasDerivAt hh j t).differentiableAt, ?_⟩
  have hd : deriv (primitive h j) = fun t ↦ -extendedFactor h j t :=
    funext fun t ↦ (primitive_hasDerivAt hh j t).deriv
  rw [hd]
  exact (extendedFactor_contDiff hh j).neg

theorem primitive_eq_zero_right {h : ℝ} (hh : 0 < h) (j : ℕ)
    {t : ℝ} (ht : h * (j + 1) ≤ t) : primitive h j t = 0 := by
  unfold primitive
  apply intervalIntegral.integral_zero_ae
  filter_upwards with u
  intro hu
  rw [uIoc_of_ge ht] at hu
  exact extendedFactor_eq_zero_right hh j hu.1.le

theorem primitive_nonneg {h : ℝ} (hh : 0 < h) (j : ℕ) (t : ℝ) :
    0 ≤ primitive h j t := by
  by_cases ht : h * (j + 1) ≤ t
  · rw [primitive_eq_zero_right hh j ht]
  · exact intervalIntegral.integral_nonneg_of_forall (le_of_not_ge ht)
      (extendedFactor_nonneg hh j)

/-- The compactly supported BFM primitive. On the positive half-line it is the tail integral. -/
def smoothPrimitive (h : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  negativeCutoff h t * primitive h j t

theorem smoothPrimitive_contDiff {h : ℝ} (hh : 0 < h) (j : ℕ) :
    ContDiff ℝ ∞ (smoothPrimitive h j) :=
  (negativeCutoff_contDiff h).mul (primitive_contDiff hh j)

theorem smoothPrimitive_eq_primitive {h : ℝ} (hh : 0 < h) (j : ℕ)
    {t : ℝ} (ht : 0 ≤ t) : smoothPrimitive h j t = primitive h j t := by
  simp [smoothPrimitive, negativeCutoff_eq_one hh ht]

theorem smoothPrimitive_eq_zero_left {h : ℝ} (hh : 0 < h) (j : ℕ)
    {t : ℝ} (ht : t ≤ -h / 2) : smoothPrimitive h j t = 0 := by
  simp [smoothPrimitive, negativeCutoff_eq_zero hh ht]

theorem smoothPrimitive_eq_zero_right {h : ℝ} (hh : 0 < h) (j : ℕ)
    {t : ℝ} (ht : h * (j + 1) ≤ t) : smoothPrimitive h j t = 0 := by
  simp [smoothPrimitive, primitive_eq_zero_right hh j ht]

theorem smoothPrimitive_nonneg {h : ℝ} (hh : 0 < h) (j : ℕ) (t : ℝ) :
    0 ≤ smoothPrimitive h j t :=
  mul_nonneg (Integrals.chi_nonneg _) (primitive_nonneg hh j t)

theorem smoothPrimitive_hasCompactSupport {h : ℝ} (hh : 0 < h) (j : ℕ) :
    HasCompactSupport (smoothPrimitive h j) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -h / 2) (b := h * (j + 1)))
  intro t ht
  simp only [mem_Icc, not_and_or, not_le] at ht
  rcases ht with ht | ht
  · exact smoothPrimitive_eq_zero_left hh j ht.le
  · exact smoothPrimitive_eq_zero_right hh j ht.le

theorem smoothPrimitive_eq_tailIntegral {h : ℝ} (hh : 0 < h) (j : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    smoothPrimitive h j t = ∫ u in Ici t, gridFactor j (u / h) := by
  rw [smoothPrimitive_eq_primitive hh j ht]
  have hcongr : (∫ u in Ici t, gridFactor j (u / h)) =
      ∫ u in Ici t, extendedFactor h j u := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro u hu
    exact (extendedFactor_eq_gridFactor hh j (ht.trans hu)).symm
  rw [hcongr, integral_Ici_eq_integral_Ioi]
  by_cases htU : t ≤ h * (j + 1)
  · rw [primitive, intervalIntegral.integral_of_le htU]
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro u hu
    apply extendedFactor_eq_zero_right hh j
    have : ¬u ≤ h * (j + 1) := fun h ↦ hu.2 ⟨hu.1, h⟩
    exact (lt_of_not_ge this).le
  · rw [primitive_eq_zero_right hh j (le_of_not_ge htU)]
    symm
    exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
      extendedFactor_eq_zero_right hh j ((le_of_not_ge htU).trans hu.le)

theorem smoothPrimitive_hasDerivAt_pos {h : ℝ} (hh : 0 < h) (j : ℕ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (smoothPrimitive h j) (-gridFactor j (t / h)) t := by
  have heq : smoothPrimitive h j =ᶠ[𝓝 t] primitive h j := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact smoothPrimitive_eq_primitive hh j hu.le
  rw [← extendedFactor_eq_gridFactor hh j ht.le]
  exact (primitive_hasDerivAt hh j t).congr_of_eventuallyEq heq

theorem xi_le_one (j : ℕ) (y : ℝ) : Integrals.xi j y ≤ 1 := by
  cases j with
  | zero => exact Integrals.chi_le_one y
  | succ j =>
    have h0 := Integrals.chi_nonneg (y - j)
    have h1 := Integrals.chi_le_one (y - (j + 1))
    change Integrals.chi (y - (j + 1)) - Integrals.chi (y - j) ≤ 1
    linarith

theorem smoothPrimitive_le_log {h : ℝ} (hh : 0 < h) {k j : ℕ} (hj : j < k)
    {t : ℝ} (ht : 0 ≤ t) :
    smoothPrimitive h j t ≤ h * Real.log (k + 1) := by
  rw [smoothPrimitive_eq_primitive hh j ht]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hU : h * (j + 1) ≤ h * k := by
    apply mul_le_mul_of_nonneg_left _ hh.le
    exact_mod_cast hj
  have hlog : 0 ≤ Real.log (k + 1) := Real.log_nonneg (by linarith)
  by_cases htU : h * (j + 1) ≤ t
  · rw [primitive_eq_zero_right hh j htU]
    exact mul_nonneg hh.le hlog
  · have hc := (extendedFactor_contDiff hh j (n := 0)).continuous
    have hgc : ContinuousOn (fun u : ℝ ↦ g (u / h)) (Icc 0 (h * k)) := by
      apply continuousOn_const.div (by fun_prop)
      intro u hu
      have : 0 ≤ u / h := div_nonneg hu.1 hh.le
      linarith
    calc
      primitive h j t ≤ ∫ u in 0..h * k, extendedFactor h j u := by
        exact intervalIntegral.integral_mono_interval ht (le_of_not_ge htU) hU
          (Eventually.of_forall fun _ ↦ extendedFactor_nonneg hh j _)
          (hc.intervalIntegrable _ _)
      _ ≤ ∫ u in 0..h * k, g (u / h) := by
        apply intervalIntegral.integral_mono_on (mul_nonneg hh.le hk)
          (hc.intervalIntegrable _ _)
          (hgc.intervalIntegrable_of_Icc (mul_nonneg hh.le hk))
        intro u hu
        rw [extendedFactor_eq_gridFactor hh j hu.1, gridFactor]
        apply mul_le_of_le_one_left
        · exact div_nonneg zero_le_one (by linarith [div_nonneg hu.1 hh.le])
        · exact xi_le_one j _
      _ = h * Real.log (k + 1) := by
        rw [intervalIntegral.integral_comp_div _ hh.ne']
        simp only [zero_div, mul_div_cancel_left₀ _ hh.ne', smul_eq_mul]
        congr 1
        convert integral_g (k := (k : ℝ) + 1) (by linarith) using 1; congr 1; ring

end

end Erdos287.ClassicalDI.KernelData.Coefficients
