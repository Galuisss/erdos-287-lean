import Erdos287.RootDistributionReduction.FixedPoissonLogTest
import Erdos287.RootDistributionReduction.GeometricDyadicScale

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff

def poissonBlockFrequency (M H B : ℝ) : ℝ := M / (4 * Real.pi) * Real.sqrt (H / B)

theorem exp_log_ratio_half {U V : ℝ} (hU : 0 < U) (hV : 0 < V) :
    Real.exp ((Real.log U - Real.log V) / 2) = Real.sqrt (U / V) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hU hV), Real.log_div hU.ne' hV.ne']
  congr 1
  ring

theorem poissonBlockFrequency_argument {M H B h b L : ℝ}
    (hH : 0 < H) (hB : 0 < B) (hh : 0 < h) (hb : 0 < b) (hL : 0 < L) :
    poissonBlockFrequency M H B * (4 * Real.pi * Real.sqrt (h * b) / L) *
      Real.exp ((Real.log (h / H) - Real.log (b / B)) / 2) = M * h / L := by
  rw [exp_log_ratio_half (by positivity) (by positivity)]
  have hρ : 0 < (h / H) / (b / B) := by positivity
  have hid : H / B * (h * b) * ((h / H) / (b / B)) = h ^ (2 : ℕ) := by
    field_simp
    <;> ring
  have hs : Real.sqrt (H / B) * Real.sqrt (h * b) * Real.sqrt ((h / H) / (b / B)) = h := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ H / B),
      ← Real.sqrt_mul (by positivity : 0 ≤ H / B * (h * b)), hid, Real.sqrt_sq hh.le]
  unfold poissonBlockFrequency
  calc
    _ = (M / L) * (Real.sqrt (H / B) * Real.sqrt (h * b) * Real.sqrt ((h / H) / (b / B))) := by
      field_simp
      <;> ring
    _ = _ := by rw [hs]; ring

theorem poissonBlockFrequency_div_Y {M H B C : ℝ}
    (hH : 0 < H) (hB : 0 < B) (hC : 0 < C) :
    poissonBlockFrequency M H B / poissonBlockY H B C = M * H / (2 * C) := by
  have hs : Real.sqrt (H / B) * Real.sqrt (H * B) = H := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ H / B),
      show H / B * (H * B) = H ^ (2 : ℕ) by field_simp, Real.sqrt_sq hH.le]
  unfold poissonBlockFrequency poissonBlockY
  calc
    _ = M / (2 * C) * (Real.sqrt (H / B) * Real.sqrt (H * B)) := by
      field_simp
      <;> ring
    _ = _ := by rw [hs]; ring

theorem poissonBlockFrequency_div_Y_le {M H B C h L : ℝ}
    (hH : 0 < H) (hB : 0 < B) (hC : 0 < C) (hh : H ≤ h) (hL : 0 < L) (hLC : L ≤ 2 * C) :
    |poissonBlockFrequency M H B / poissonBlockY H B C| ≤ |M * h / L| := by
  rw [poissonBlockFrequency_div_Y hH hB hC]
  have hh0 : 0 < h := hH.trans_le hh
  rw [abs_div, abs_mul, abs_of_pos hH, abs_of_pos (by positivity : 0 < 2 * C),
    abs_div, abs_mul, abs_of_pos hh0, abs_of_pos hL]
  apply (div_le_div_iff₀ (by positivity : 0 < 2 * C) hL).mpr
  have hm := mul_le_mul hh hLC hL.le hh0.le
  have hm' := mul_le_mul_of_nonneg_left hm (abs_nonneg M)
  nlinarith only [hm']

theorem four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have hh := Real.add_one_le_exp (1 : ℝ)
  have hs := mul_le_mul hh hh (by norm_num : (0 : ℝ) ≤ 1 + 1) (Real.exp_nonneg 1)
  rw [← Real.exp_add] at hs
  norm_num at hs ⊢
  exact hs

/-- The original cutoff on a fixed h, b, L rectangle is an integral of a
single fixed LogTest family and two independent unit-modulus columns. -/
theorem poissonBlock_source_mellin_inverse (r : ℕ) {M H B C h b L : ℝ}
    (hH : 0 < H) (hB : 0 < B) (hC : 0 < C)
    (hh : H ≤ h ∧ h ≤ 2 * H) (hb : B ≤ b ∧ b ≤ 2 * B) (hL : C ≤ L ∧ L ≤ 2 * C)
    (hY : 100 * Real.exp 3 ≤ poissonBlockY H B C) :
    𝓕 (DICutoff.schwartzPhi r) (M * h / L) =
      ∫ ξ : ℂ, geometricMellinPhase ξ.im (h / H) * geometricMellinPhase (-ξ.im) (b / B) *
        poissonPlaneDensity r (poissonBlockFrequency M H B / poissonBlockY H B C) ξ *
          ((poissonBumpLogTest r (poissonBlockY H B C) hY).mellinTwist
            (-2 * Real.pi * ξ.re)).physical (4 * Real.pi * Real.sqrt (h * b) / L) := by
  have hh0 : 0 < h := hH.trans_le hh.1
  have hb0 : 0 < b := hB.trans_le hb.1
  have hL0 : 0 < L := hC.trans_le hL.1
  have hw := poissonBlockY_window hH hB hC hh hb hL
  rw [← poissonBlockFrequency_argument hH hB hh0 hb0 hL0]
  apply poissonPlane_source_mellin_inverse r _ _ hY (by positivity)
    ⟨hw.1, hw.2.trans four_le_exp_two⟩
  · exact ⟨(le_div_iff₀ hH).mpr (by simpa using hh.1), (div_le_iff₀ hH).mpr hh.2⟩
  · exact ⟨(le_div_iff₀ hB).mpr (by simpa using hb.1), (div_le_iff₀ hB).mpr hb.2⟩

end

end Erdos287.PairPrimeMoment
