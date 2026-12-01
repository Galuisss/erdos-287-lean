module

public import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.Envelope
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory
open scoped SchwartzMap FourierTransform

def typeIISharedBoxEnvelope (K M T Cmin Cmax v : ℝ) : ℝ :=
  typeIISharedProfileEnvelope K (2 * M * T / Cmin) (M * T / Cmax) v

theorem typeIISharedBoxEnvelope_integrable (K : ℝ) {M T Cmin Cmax : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hCmax : 0 < Cmax) :
    Integrable (typeIISharedBoxEnvelope K M T Cmin Cmax) :=
  typeIISharedProfileEnvelope_integrable _ _ (by positivity)

theorem typeIISharedBoxEnvelope_integral {K M T Cmin Cmax : ℝ}
    (hK : 0 ≤ K) (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin) (hCmax : 0 < Cmax)
    (hratio : Cmax ≤ 16 * Cmin) :
    (∫ v : ℝ, typeIISharedBoxEnvelope K M T Cmin Cmax v) ≤ 128 * K := by
  have hc : Cmax / Cmin ≤ 16 := (div_le_iff₀ hCmin).mpr hratio
  calc
    _ = 2 * Real.pi * (Cmax / Cmin) * K := by
      change (∫ v : ℝ, typeIISharedProfileEnvelope K (2 * M * T / Cmin) (M * T / Cmax) v) = _
      rw [typeIISharedProfileEnvelope_integral K _ (by positivity)]
      field_simp <;> ring
    _ ≤ 2 * Real.pi * 16 * K := by gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le hK]

theorem typeIIShared_box_envelope (ψ : 𝓢(ℝ, ℂ)) {K M T Cmin Cmax C t : ℝ}
    (hK : 0 ≤ K) (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ C) (hCC : C ≤ Cmax) (ht : T ≤ |t|) (htt : |t| ≤ 2 * T)
    (hψ : ∀ y : ℝ, (1 + |y|) ^ 2 * ‖(𝓕 ψ) y‖ ≤ K) (j h z v : ℝ) :
    ‖typeIISharedDoubleKernel ψ (M * t / C) j h z v‖ ≤
      typeIISharedBoxEnvelope K M T Cmin Cmax v := by
  have hC0 := hCmin.trans_le hC
  have hCmax := hC0.trans_le hCC
  have ha : |M * t / C| = M * |t| / C := by
    rw [abs_div, abs_mul, abs_of_pos hM, abs_of_pos hC0]
  have hmin : M * T / Cmax ≤ |M * t / C| := by
    rw [ha]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ht hM.le) hC0 hCC
  have hmax : |M * t / C| ≤ 2 * M * T / Cmin := by
    rw [ha]
    have hh : M * |t| ≤ 2 * M * T := by nlinarith only [mul_le_mul_of_nonneg_left htt hM.le]
    exact div_le_div₀ (by positivity) hh hCmin hC
  exact typeIISharedDoubleKernel_envelope ψ hK (by positivity) hmin hmax hψ j h z v

end
end Erdos287.PairPrimeMoment
