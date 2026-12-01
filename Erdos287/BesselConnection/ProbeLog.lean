import Erdos287.SpectralProbe.Bessel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The fixed smooth probe in logarithmic coordinates. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def logRaw (v : ℝ) : ℝ := raw (Real.exp v)
def logProbe (v : ℝ) : ℝ := probeR (Real.exp v)
def logPhase (k v : ℝ) : ℂ := Complex.exp (((k * v : ℝ) : ℂ) * Complex.I)
def probeFourier (k : ℝ) : ℂ :=
  ∫ v in Icc (0 : ℝ) (Real.log 2), (logProbe v : ℂ) * logPhase k v

def hardFourier (k : ℝ) : ℂ := ∫ v in Icc (0 : ℝ) (Real.log 2), logPhase k v

lemma continuous_logRaw : Continuous logRaw := raw_contDiff.continuous.comp Real.continuous_exp
lemma continuous_logProbe : Continuous logProbe :=
  (raw_contDiff.continuous.div_const mass).comp Real.continuous_exp
lemma continuous_logPhase (k : ℝ) : Continuous (logPhase k) := by unfold logPhase; fun_prop

lemma logRaw_support {v : ℝ} (hv : logRaw v ≠ 0) : 0 ≤ v ∧ v ≤ Real.log 2 := by
  have h := raw_support hv
  exact ⟨by simpa using Real.log_le_log (by norm_num : (0 : ℝ) < 1) h.1,
    by simpa using Real.log_le_log (Real.exp_pos v) h.2⟩

lemma logRaw_bounds (v : ℝ) : 0 ≤ logRaw v ∧ logRaw v ≤ 1 := raw_bounds _
lemma logProbe_nonneg (v : ℝ) : 0 ≤ logProbe v := probeR_nonneg _
lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma norm_logPhase (k v : ℝ) : ‖logPhase k v‖ = 1 := by
  simp [logPhase, Complex.norm_exp]

lemma integral_logRaw : (∫ v in Icc (0 : ℝ) (Real.log 2), logRaw v) = mass := by
  have hcut : (∫ v : ℝ, logRaw v) = ∫ v in Icc (0 : ℝ) (Real.log 2), logRaw v := by
    rw [← setIntegral_univ]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
    intro v hv
    by_contra hz
    exact hv.2 (logRaw_support hz)
  rw [← hcut]
  have he := integral_comp_exp (fun s : ℝ => raw s / s)
  change (∫ v : ℝ, Real.exp v * (raw (Real.exp v) / Real.exp v)) = mass at he
  convert! he using 1
  congr 1
  funext v
  unfold logRaw
  field_simp

lemma integral_logProbe : (∫ v in Icc (0 : ℝ) (Real.log 2), logProbe v) = 1 := by
  change (∫ v in Icc (0 : ℝ) (Real.log 2), logRaw v / mass) = 1
  rw [integral_div, integral_logRaw, div_self mass_pos.ne']

lemma mass_ge_plateau : Real.log (199 / 101) ≤ mass := by
  have hplateau : (∫ s in Icc (101 / 100 : ℝ) (199 / 100), raw s / s) =
      Real.log (199 / 101 : ℝ) := by
    calc
      _ = ∫ s in Icc (101 / 100 : ℝ) (199 / 100), 1 / s :=
        setIntegral_congr_fun measurableSet_Icc (fun s hs => by rw [raw_one hs])
      _ = _ := by
        rw [integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (101 / 100 : ℝ) ≤ 199 / 100),
          integral_one_div_of_pos (by norm_num) (by norm_num)]
        congr 1
        norm_num
  rw [← hplateau]
  apply setIntegral_mono_set mass_integrable _
    (Eventually.of_forall (fun s hs => (show (0 : ℝ) < 101 / 100 by norm_num).trans_le hs.1))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact div_nonneg (raw_bounds s).1 hs.le

/-- The smooth probe differs from the hard logarithmic interval only at a small edge mass. -/
lemma probe_edge_mass_le : Real.log 2 - mass ≤ 1 / 60 := by
  have he : Real.log 2 - Real.log (199 / 101 : ℝ) = Real.log (202 / 199 : ℝ) := by
    rw [← Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (199 / 101 : ℝ) ≠ 0)]
    norm_num
  calc
    _ ≤ Real.log 2 - Real.log (199 / 101 : ℝ) := sub_le_sub_left mass_ge_plateau _
    _ = _ := he
    _ ≤ (202 / 199 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    _ ≤ _ := by norm_num

end
end Erdos287.SpectralProbe
