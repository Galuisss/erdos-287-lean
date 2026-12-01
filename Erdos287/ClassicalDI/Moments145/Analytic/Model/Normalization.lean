import Erdos287.ClassicalDI.Moments145.Analytic.Model.Gram
import Erdos287.ClassicalDI.Moments145.Analytic.Model.Physical
import Erdos287.EulerFactors.ZetaModel

/-! Evaluation of the actual normalized rational model as the sieve integral `I`. -/

namespace Erdos287.ClassicalDI.Moments145.Analytic.Model

noncomputable section

variable [KernelData.Profile]

open Erdos287.SieveModelIntegral

open Complex MeasureTheory Filter KernelData.Coefficients Erdos287.KernelIntegrals KernelData.Integrals

theorem scaled_coordinatePoleFactor_eq {N : ℝ} (hN : 1 < N) (s t : ℝ) :
    (Real.log N : ℂ) * ZetaApprox.coordinatePoleFactor (KernelData.Coefficients.mellinShift N s) (KernelData.Coefficients.mellinShift N t) =
      rationalKernel s t := by
  have hv0 : (Real.log N : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.log_pos hN).ne'
  have hsum : frequency s + frequency t ≠ 0 := ne_zero_of_re_pos (by simp)
  change (Real.log N : ℂ) * ((frequency s / Real.log N) * (frequency t / Real.log N) /
    (frequency s / Real.log N + frequency t / Real.log N)) =
    frequency s * frequency t / (frequency s + frequency t)
  rw [← add_div]
  field_simp

def poleModel (k : ℕ) (N h δ : ℝ) (st : (Fin k → ℝ) × (Fin k → ℝ)) : ℂ :=
  KernelData.Coefficients.kernelMellinDensity k h δ st.1 * KernelData.Coefficients.kernelMellinDensity k h δ st.2 *
    ∏ i, ZetaApprox.coordinatePoleFactor (KernelData.Coefficients.mellinShift N (st.1 i)) (KernelData.Coefficients.mellinShift N (st.2 i))

theorem scaled_poleModel_eq (k : ℕ) {N : ℝ} (hN : 1 < N) (h δ : ℝ)
    (st : (Fin k → ℝ) × (Fin k → ℝ)) :
    (Real.log N : ℂ) ^ k * poleModel k N h δ st = mellinModel k h δ st := by
  have hprod : (Real.log N : ℂ) ^ k *
      (∏ i, ZetaApprox.coordinatePoleFactor (KernelData.Coefficients.mellinShift N (st.1 i)) (KernelData.Coefficients.mellinShift N (st.2 i))) =
      ∏ i, rationalKernel (st.1 i) (st.2 i) := by
    calc
      _ = ∏ i, (Real.log N : ℂ) *
          ZetaApprox.coordinatePoleFactor (KernelData.Coefficients.mellinShift N (st.1 i)) (KernelData.Coefficients.mellinShift N (st.2 i)) := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = _ := Finset.prod_congr rfl (fun i _ => scaled_coordinatePoleFactor_eq hN (st.1 i) (st.2 i))
  unfold poleModel mellinModel
  calc
    _ = (KernelData.Coefficients.kernelMellinDensity k h δ st.1 * KernelData.Coefficients.kernelMellinDensity k h δ st.2) *
        ((Real.log N : ℂ) ^ k * ∏ i, ZetaApprox.coordinatePoleFactor
          (KernelData.Coefficients.mellinShift N (st.1 i)) (KernelData.Coefficients.mellinShift N (st.2 i))) := by ring
    _ = _ := by rw [hprod]

theorem poleModel_integrable (k : ℕ) {N h : ℝ} (hN : 1 < N) (hh : 0 < h) (δ : ℝ) :
    Integrable (poleModel k N h δ) := by
  have hc : IsUnit ((Real.log N : ℂ) ^ k) := isUnit_iff_ne_zero.mpr
    (pow_ne_zero k (ofReal_ne_zero.mpr (Real.log_pos hN).ne'))
  apply (integrable_const_mul_iff hc _).mp
  have heq : (fun st => (Real.log N : ℂ) ^ k * poleModel k N h δ st) = mellinModel k h δ :=
    funext (scaled_poleModel_eq k hN h δ)
  rw [heq]
  exact mellinModel_integrable k hh δ


end

end Erdos287.ClassicalDI.Moments145.Analytic.Model
