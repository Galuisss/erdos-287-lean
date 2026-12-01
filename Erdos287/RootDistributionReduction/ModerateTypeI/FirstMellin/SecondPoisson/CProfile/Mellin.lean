import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Test

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory
open scoped SchwartzMap FourierTransform

theorem typeIFirstFourier_log_mellin_inverse (r : ℕ) (τ a : ℝ) {z : ℝ} (hz : 0 < z)
    (hlog : -2 ≤ Real.log z ∧ Real.log z ≤ 4) :
    (𝓕 (twistedSchwartzPhi r τ)) (a * z) =
      ∫ s : ℝ, geometricMellinPhase s z * typeIFirstMellinDensity r τ a s := by
  have hφ : DICutoff.phi r (Real.log z / 2 + 2) = 1 :=
    DICutoff.phi_eq_one ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  have hi := typeIFirstFourierSchwartz_inversion r τ a (Real.log z)
  rw [typeIFirstFourierProfile, DICutoff.schwartzPhi_apply, hφ, Complex.ofReal_one,
    one_mul, Real.exp_log hz] at hi
  simpa only [geometricMellinPhase, mul_assoc] using hi

theorem typeISecondCSourceTest_physical (a : ℝ) {Y : ℝ} (hY : 100 * Real.exp 6 ≤ Y)
    (s t : ℝ) {x : ℝ} (hx : 0 < x) :
    (typeISecondCSourceTest a Y hY s t).physical x =
      typeIFirstMellinDensity DICutoff.order 0 a s * typeISecondLogPhiDensity DICutoff.order t *
        geometricMellinPhase s 2 * geometricMellinPhase (s - t) (Y * x) *
          (typeISecondWideBump DICutoff.order Y hY).physical x := by
  have hY0 : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 6).trans_le hY
  rw [typeISecondCSourceTest, scaledSourceLogTest_physical,
    BesselTransform.LogTest.mellinTwist_physical _ _ hY0 hx]
  have he : Complex.exp (-Complex.I * ((-2 * Real.pi * (s - t) : ℝ) : ℂ) *
      (Real.log (Y * x) : ℂ)) = geometricMellinPhase (s - t) (Y * x) := by
    unfold geometricMellinPhase
    congr 1
    push_cast
    ring
  rw [he]
  ring

theorem typeISecond_c_phase_factor {H W V S K X : ℝ}
    (hH : 0 < H) (hW : 0 < W) (hV : 0 < V) (hS : 0 < S)
    (hlog : Real.log S = Real.log K + (Real.log H + Real.log W) / 2 - Real.log X)
    (s t : ℝ) :
    geometricMellinPhase (-s) V * geometricMellinPhase (t - s) K *
      geometricMellinPhase ((s + t) / 2) H * geometricMellinPhase ((t - s) / 2) W *
        geometricMellinPhase s 2 * geometricMellinPhase (s - t) X =
      geometricMellinPhase s (2 * H / (V * S)) * geometricMellinPhase t S := by
  have hz : Real.log (2 * H / (V * S)) = Real.log 2 + Real.log H - Real.log V - Real.log S := by
    rw [Real.log_div (mul_pos (by norm_num) hH).ne' (mul_pos hV hS).ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hH.ne', Real.log_mul hV.ne' hS.ne']
    ring
  simp only [geometricMellinPhase, ← Complex.exp_add]
  congr 1
  rw [hz, hlog]
  push_cast
  ring

/-- Both literal cutoff factors are included. All c dependence is in the physical test. -/
theorem typeISecond_c_profile_mellin (a : ℝ) {Y H W V S K x : ℝ}
    (hY : 100 * Real.exp 6 ≤ Y) (hH : 0 < H) (hW : 0 < W) (hV : 0 < V)
    (hS : 0 < S) (hx : 0 < x)
    (hlog : Real.log S = Real.log K + (Real.log H + Real.log W) / 2 - Real.log (Y * x))
    (hz : DICutoff.schwartzPhi DICutoff.order S ≠ 0 →
      -2 ≤ Real.log (2 * H / (V * S)) ∧ Real.log (2 * H / (V * S)) ≤ 4)
    (hwindow : DICutoff.schwartzPhi DICutoff.order S ≠ 0 →
      -2 ≤ Real.log (Y * x) ∧ Real.log (Y * x) ≤ 4) :
    DICutoff.schwartzPhi DICutoff.order S *
      (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (a * (2 * H / (V * S))) =
      ∫ s : ℝ, ∫ t : ℝ,
        (geometricMellinPhase (-s) V * geometricMellinPhase (t - s) K) *
          geometricMellinPhase ((s + t) / 2) H * geometricMellinPhase ((t - s) / 2) W *
            (typeISecondCSourceTest a Y hY s t).physical x := by
  have hp (s t : ℝ) :
      (geometricMellinPhase (-s) V * geometricMellinPhase (t - s) K) *
        geometricMellinPhase ((s + t) / 2) H * geometricMellinPhase ((t - s) / 2) W *
          (typeISecondCSourceTest a Y hY s t).physical x =
      (typeISecondWideBump DICutoff.order Y hY).physical x *
        (geometricMellinPhase s (2 * H / (V * S)) * typeIFirstMellinDensity DICutoff.order 0 a s) *
        (geometricMellinPhase t S * typeISecondLogPhiDensity DICutoff.order t) := by
    rw [typeISecondCSourceTest_physical a hY s t hx]
    have hh := typeISecond_c_phase_factor hH hW hV hS hlog s t
    calc
      _ = (geometricMellinPhase (-s) V * geometricMellinPhase (t - s) K *
          geometricMellinPhase ((s + t) / 2) H * geometricMellinPhase ((t - s) / 2) W *
          geometricMellinPhase s 2 * geometricMellinPhase (s - t) (Y * x)) *
          (typeIFirstMellinDensity DICutoff.order 0 a s * typeISecondLogPhiDensity DICutoff.order t *
            (typeISecondWideBump DICutoff.order Y hY).physical x) := by ring
      _ = _ := by rw [hh]; ring
  simp_rw [hp]
  simp_rw [integral_const_mul]
  rw [← typeISecondLogPhi_mellin_inverse DICutoff.order hS, integral_mul_const, integral_const_mul]
  by_cases hφ : DICutoff.schwartzPhi DICutoff.order S = 0
  · rw [hφ, zero_mul, mul_zero]
  · rw [typeISecondWideBump_physical_one DICutoff.order hY hx (hwindow hφ), one_mul]
    rw [← typeIFirstFourier_log_mellin_inverse DICutoff.order 0 a
      (div_pos (mul_pos (by norm_num) hH) (mul_pos hV hS)) (hz hφ), twistedSchwartzPhi_zero]
    ring

end

end Erdos287.PairPrimeMoment
