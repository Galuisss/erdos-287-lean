import Erdos287.RootDistributionReduction.CutoffLogDerivatives
import Erdos287.BesselTransform.Basic

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff

def poissonLogProfile (r : ℕ) (Y A a u : ℝ) : ℂ :=
  (DICutoff.phi r (u + Real.log Y + 2) : ℂ) *
    ((A * Real.exp u : ℝ) : ℂ) * 𝓕 (DICutoff.schwartzPhi r) (a * Real.exp u)

theorem poissonLogProfile_contDiff (r : ℕ) (Y A a : ℝ) :
    ContDiff ℝ ∞ (poissonLogProfile r Y A a) := by
  have hb : ContDiff ℝ ∞ (fun u : ℝ ↦ DICutoff.phi r (u + Real.log Y + 2)) :=
    (DICutoff.phi_contDiff r).comp ((contDiff_id.add contDiff_const).add contDiff_const)
  have he : ContDiff ℝ ∞ (fun u : ℝ ↦ A * Real.exp u) := contDiff_const.mul Real.contDiff_exp
  have hf : ContDiff ℝ ∞ (fun u : ℝ ↦ a * Real.exp u) := contDiff_const.mul Real.contDiff_exp
  exact ((Complex.ofRealCLM.contDiff.comp hb).mul (Complex.ofRealCLM.contDiff.comp he)).mul
    (((𝓕 (DICutoff.schwartzPhi r)).smooth ⊤).comp hf)

theorem poissonLogProfile_support (r : ℕ) (Y A a : ℝ) :
    Function.support (poissonLogProfile r Y A a) ⊆
      Icc (-3 / 2 - Real.log Y) (3 - Real.log Y) := by
  intro u hu
  have hb : DICutoff.phi r (u + Real.log Y + 2) ≠ 0 := by
    intro hz
    exact hu (by simp only [poissonLogProfile, hz, Complex.ofReal_zero, zero_mul])
  have hs := DICutoff.support_phi_subset r hb
  constructor <;> linarith [hs.1, hs.2]

theorem poissonLogProfile_hasCompactSupport (r : ℕ) (Y A a : ℝ) :
    HasCompactSupport (poissonLogProfile r Y A a) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (poissonLogProfile_support r Y A a)

/-- The original Poisson cutoff in the exact physical variable used by the trace. -/
def poissonLogTest (r : ℕ) (Y A a : ℝ) (hY : 100 * Real.exp 3 ≤ Y) :
    BesselTransform.LogTest Y where
  profile := poissonLogProfile r Y A a
  smooth := poissonLogProfile_contDiff r Y A a
  compact := poissonLogProfile_hasCompactSupport r Y A a
  window u hu := by
    have hY0 : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 3).trans_le hY
    have hs := poissonLogProfile_support r Y A a hu
    have hyexp : Y * Real.exp u = Real.exp (u + Real.log Y) := by
      rw [Real.exp_add, Real.exp_log hY0]
      ring
    have he : Y * Real.exp u ≤ Real.exp 3 := by
      rw [hyexp]
      exact Real.exp_le_exp.mpr (by linarith [hs.2])
    refine ⟨?_, he.trans (Real.exp_le_exp.mpr (by norm_num)), ?_⟩
    · rw [hyexp]
      exact Real.exp_le_exp.mpr (by linarith [hs.1])
    · have hh := mul_le_mul_of_nonneg_right hY (Real.exp_nonneg u)
      have hh' : 100 * Real.exp 3 * Real.exp u ≤ Real.exp 3 := hh.trans he
      nlinarith only [hh', Real.exp_pos (3 : ℝ)]

theorem poissonLogTest_physical (r : ℕ) (Y A a : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    {x : ℝ} (hx : 0 < x) (hlo : 1 ≤ Y * x) (hhi : Y * x ≤ Real.exp 2) :
    (poissonLogTest r Y A a hY).physical x =
      ((A * x : ℝ) : ℂ) * 𝓕 (DICutoff.schwartzPhi r) (a * x) := by
  have hY0 : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 3).trans_le hY
  have hlog : 0 ≤ Real.log x + Real.log Y ∧ Real.log x + Real.log Y ≤ 2 := by
    rw [← Real.log_mul hx.ne' hY0.ne']
    constructor
    · exact Real.log_nonneg (by nlinarith only [hlo])
    · have hh : Real.log (Y * x) ≤ Real.log (Real.exp 2) := Real.log_le_log (by positivity) hhi
      simpa only [Real.log_exp, mul_comm] using hh
  have hb : DICutoff.phi r (Real.log x + Real.log Y + 2) = 1 :=
    DICutoff.phi_eq_one ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  simp only [BesselTransform.LogTest.physical, ite_eq_left hx, poissonLogTest,
    poissonLogProfile, hb, Complex.ofReal_one, one_mul, Real.exp_log hx]

/-- Both the amplitude and Fourier argument are those of the original row. -/
theorem poissonLogTest_trace_value (r : ℕ) {Y M h b L : ℝ}
    (hY : 100 * Real.exp 3 ≤ Y) (hhb : 0 < |h * b|) (hL : 0 < L)
    (hlo : 1 ≤ Y * (4 * Real.pi * Real.sqrt |h * b| / L))
    (hhi : Y * (4 * Real.pi * Real.sqrt |h * b| / L) ≤ Real.exp 2) :
    (poissonLogTest r Y (M / (4 * Real.pi * Real.sqrt |h * b|))
      (M * h / (4 * Real.pi * Real.sqrt |h * b|)) hY).physical
        (4 * Real.pi * Real.sqrt |h * b| / L) =
      ((M / L : ℝ) : ℂ) * 𝓕 (DICutoff.schwartzPhi r) (M * h / L) := by
  have hd : 4 * Real.pi * Real.sqrt |h * b| ≠ 0 := by positivity
  rw [poissonLogTest_physical r _ _ _ hY (by positivity) hlo hhi]
  congr 2 <;> field_simp

end

end Erdos287.PairPrimeMoment
