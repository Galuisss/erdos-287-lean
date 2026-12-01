import Erdos287.KuznetsovRadial.SameSignScaledPairing

/-! Actual compact DI tests realizing arbitrary local smooth logarithmic tests at every positive height. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ContDiff

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def localTestDilation (c : ℝ) : ℝ := 1 + 100 * Real.exp (c + 1)
def localTestScale (c : ℝ) : ℝ := localTestDilation c * Real.exp (-c)

lemma localTestDilation_one_le (c : ℝ) : 1 ≤ localTestDilation c := by
  unfold localTestDilation
  linarith [Real.exp_pos (c + 1)]

lemma localTestDilation_pos (c : ℝ) : 0 < localTestDilation c :=
  lt_of_lt_of_le zero_lt_one (localTestDilation_one_le c)

lemma localTestScale_pos (c : ℝ) : 0 < localTestScale c :=
  mul_pos (localTestDilation_pos c) (Real.exp_pos _)

def localLogTest (c : ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : Function.support φ ⊆ Ioo (c - 1) (c + 1)) : LogTest (localTestScale c) where
  profile u := (φ (u + Real.log (localTestDilation c)) : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp (hφ.comp (contDiff_id.add contDiff_const))
  compact := by
    apply HasCompactSupport.intro (K := Icc (c - 1 - Real.log (localTestDilation c))
      (c + 1 - Real.log (localTestDilation c))) isCompact_Icc
    intro u hu
    have hz : φ (u + Real.log (localTestDilation c)) = 0 := by
      by_contra hn
      have hh := hs hn
      exact hu ⟨by linarith [hh.1], by linarith [hh.2]⟩
    simp only [hz, Complex.ofReal_zero]
  window u hu := by
    have hn : φ (u + Real.log (localTestDilation c)) ≠ 0 := by
      intro hz
      exact hu (by simp only [hz, Complex.ofReal_zero])
    have hh := hs hn
    have ha := localTestDilation_pos c
    have he : localTestScale c * Real.exp u =
        Real.exp (u + Real.log (localTestDilation c) - c) := by
      rw [localTestScale, Real.exp_sub, Real.exp_add, Real.exp_log ha, Real.exp_neg]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [he]
      exact Real.exp_le_exp.mpr (by linarith [hh.1])
    · rw [he]
      exact Real.exp_le_exp.mpr (by linarith [hh.2])
    · have hex : Real.exp u * localTestDilation c < Real.exp (c + 1) := by
        have h := Real.exp_lt_exp.mpr hh.2
        rwa [Real.exp_add, Real.exp_log ha] at h
      have hb : 100 * Real.exp (c + 1) ≤ localTestDilation c := by
        unfold localTestDilation
        linarith
      apply (mul_le_mul_iff_right₀ ha).mp
      nlinarith

/-- Every local smooth logarithmic test is an actual dilated physical `LogTest`. -/
theorem localLogTest_dilatedPhysical (c : ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : Function.support φ ⊆ Ioo (c - 1) (c + 1)) {x : ℝ} (hx : 0 < x) :
    dilatedPhysical (localLogTest c φ hφ hs) (localTestDilation c) x = (φ (Real.log x) : ℂ) := by
  have ha := localTestDilation_pos c
  simp only [dilatedPhysical, LogTest.physical, ite_eq_left (div_pos hx ha), localLogTest]
  rw [Real.log_div hx.ne' ha.ne', sub_add_cancel]

theorem localLogTest_dilatedPhysical_exp (c : ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : Function.support φ ⊆ Ioo (c - 1) (c + 1)) (u : ℝ) :
    dilatedPhysical (localLogTest c φ hφ hs) (localTestDilation c) (Real.exp u) = (φ u : ℂ) := by
  rw [localLogTest_dilatedPhysical c φ hφ hs (Real.exp_pos u), Real.log_exp]

end

end Erdos287.KuznetsovRadial
