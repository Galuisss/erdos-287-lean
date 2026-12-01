module

public import Erdos287.PoincareBound.ScaledSynthesis
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! A concrete smooth logarithmic probe of mass one and squared mass at most `5/3`. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set
open scoped ContDiff

def bump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 49 / 100
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def raw (s : ℝ) : ℝ := bump s

theorem raw_bounds (s : ℝ) : 0 ≤ raw s ∧ raw s ≤ 1 := ⟨bump.nonneg, bump.le_one⟩

theorem raw_contDiff : ContDiff ℝ ∞ raw := bump.contDiff

theorem raw_support {s : ℝ} (hs : raw s ≠ 0) : 1 ≤ s ∧ s ≤ 2 := by
  have hm : s ∈ Function.support bump := hs
  rw [ContDiffBump.support_eq] at hm
  have hh : |s - 3 / 2| < 1 / 2 := by simpa only [bump, Metric.mem_ball, Real.dist_eq] using hm
  constructor <;> linarith [(abs_lt.mp hh).1, (abs_lt.mp hh).2]

theorem raw_one {s : ℝ} (hs : s ∈ Icc (101 / 100 : ℝ) (199 / 100)) : raw s = 1 := by
  apply bump.one_of_mem_closedBall
  change dist s (3 / 2 : ℝ) ≤ 49 / 100
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hs.1, hs.2]

theorem integrable_logWeight {f : ℝ → ℝ} (hf : Continuous f)
    (hcut : ∀ s, f s ≠ 0 → 1 ≤ s ∧ s ≤ 2) :
    IntegrableOn (fun s => f s / s) (Ioi (0 : ℝ)) := by
  have hc : ContinuousOn (fun s => f s / s) (Icc (1 : ℝ) 2) :=
    hf.continuousOn.div continuousOn_id (fun s hs => ne_of_gt (by linarith [hs.1]))
  apply (hc.integrableOn_compact isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi
  intro s hs
  have hz : f s = 0 := by by_contra h; exact hs.2 (hcut s h)
  rw [hz, zero_div]

def mass : ℝ := ∫ s in Ioi (0 : ℝ), raw s / s

theorem mass_integrable : IntegrableOn (fun s => raw s / s) (Ioi (0 : ℝ)) :=
  integrable_logWeight raw_contDiff.continuous (fun _ => raw_support)

theorem plateau_log_lower : (3 / 5 : ℝ) ≤ Real.log (199 / 101) := by
  have h₁ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 199 / 200)
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101 / 100)
  have heq : Real.log (199 / 101 : ℝ) =
      Real.log 2 + Real.log (199 / 200 : ℝ) - Real.log (101 / 100 : ℝ) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (199 / 200 : ℝ) ≠ 0),
      ← Real.log_div (by norm_num : (2 : ℝ) * (199 / 200) ≠ 0) (by norm_num : (101 / 100 : ℝ) ≠ 0)]
    norm_num
  rw [heq]
  norm_num at h₁ h₂ ⊢
  linarith [Real.log_two_gt_d9]

theorem mass_lower : (3 / 5 : ℝ) ≤ mass := by
  have hplateau : (∫ s in Icc (101 / 100 : ℝ) (199 / 100), raw s / s) =
      Real.log (199 / 101 : ℝ) := by
    calc
      _ = ∫ s in Icc (101 / 100 : ℝ) (199 / 100), 1 / s :=
        setIntegral_congr_fun measurableSet_Icc (fun s hs => by rw [raw_one hs])
      _ = _ := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (101 / 100 : ℝ) ≤ 199 / 100),
          integral_one_div_of_pos (by norm_num) (by norm_num)]
        congr 1
        norm_num
  have hn : ∀ s : ℝ, 0 ≤ raw s / s := by
    intro s
    by_cases hs : raw s = 0
    · simp only [hs, zero_div, le_refl]
    · exact div_nonneg (raw_bounds s).1 (by linarith [(raw_support hs).1])
  have hm : (∫ s in Icc (101 / 100 : ℝ) (199 / 100), raw s / s) ≤ mass :=
    setIntegral_mono_set mass_integrable (.of_forall hn) (.of_forall (fun s hs => by
      change 0 < s
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 101 / 100) hs.1))
  rw [hplateau] at hm
  exact plateau_log_lower.trans hm

theorem mass_pos : 0 < mass := (by norm_num : (0 : ℝ) < 3 / 5).trans_le mass_lower

def probeR (s : ℝ) : ℝ := raw s / mass
def probe (s : ℝ) : ℂ := probeR s

theorem probe_contDiff : ContDiff ℝ ∞ probe :=
  Complex.ofRealCLM.contDiff.comp (raw_contDiff.div_const mass)

theorem probe_support {s : ℝ} (hs : probe s ≠ 0) : 1 ≤ s ∧ s ≤ 2 := by
  apply raw_support
  intro h
  exact hs (by simp only [probe, probeR, h, zero_div, Complex.ofReal_zero])

theorem probeR_nonneg (s : ℝ) : 0 ≤ probeR s := div_nonneg (raw_bounds s).1 mass_pos.le

theorem raw_square_mass_le : (∫ s in Ioi (0 : ℝ), raw s ^ 2 / s) ≤ mass := by
  have hi : IntegrableOn (fun s => raw s ^ 2 / s) (Ioi (0 : ℝ)) :=
    integrable_logWeight (raw_contDiff.continuous.pow 2)
      (fun s hs => raw_support (fun h => hs (by rw [h]; norm_num)))
  apply integral_mono_ae hi mass_integrable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  apply div_le_div_of_nonneg_right _ hs.le
  nlinarith [(raw_bounds s).1, (raw_bounds s).2]

theorem probe_logMass_le : PoincareBound.logMass probe ≤ 5 / 3 := by
  have heq (s : ℝ) : ‖probe s‖ ^ 2 / s = (mass⁻¹) ^ 2 * (raw s ^ 2 / s) := by
    simp only [probe, probeR, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
    ring
  unfold PoincareBound.logMass
  simp_rw [heq]
  rw [integral_const_mul]
  calc
    _ ≤ (mass⁻¹) ^ 2 * mass := mul_le_mul_of_nonneg_left raw_square_mass_le (sq_nonneg _)
    _ = mass⁻¹ := by field_simp
    _ ≤ _ := by
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 5) mass_lower
      norm_num only [one_div] at h
      norm_num at h ⊢
      exact h

theorem probeR_mass : (∫ s in Ioi (0 : ℝ), probeR s / s) = 1 := by
  have heq (s : ℝ) : probeR s / s = mass⁻¹ * (raw s / s) := by unfold probeR; ring
  simp_rw [heq]
  rw [integral_const_mul, show (∫ s in Ioi (0 : ℝ), raw s / s) = mass from rfl,
    inv_mul_cancel₀ mass_pos.ne']

end

end Erdos287.SpectralProbe
