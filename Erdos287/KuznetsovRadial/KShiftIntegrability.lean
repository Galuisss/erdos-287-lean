import Erdos287.KuznetsovRadial.KOrderShift
import Erdos287.BesselConnection.OrderAnalytic

/-! Absolute convergence of the shifted imaginary-order K Fourier resolutions. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform

lemma integrable_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => Real.exp (-a * |t|)) := by
  have hp : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).congr_fun _ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [abs_of_pos (show 0 < t from ht)]
  have hn : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Iic 0) := by
    convert! hp.comp_neg using 1
    · ext t
      simp only [abs_neg]
    · ext t
      simp
  rw [← integrableOn_univ, ← Iic_union_Ici (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hn, hp⟩

def weightedImaginaryK (x θ t : ℝ) : ℂ :=
  (Real.exp (-θ * t) : ℂ) * BesselTransform.K ((t : ℂ) * Complex.I) x

theorem norm_weightedImaginaryK_le {x θ δ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ)
    (hδpi : δ < Real.pi / 2) (hθδ : |θ| < δ) (t : ℝ) :
    ‖weightedImaginaryK x θ t‖ ≤ SpectralKernel.K 0 (x * Real.cos δ) *
      Real.exp (-(δ - |θ|) * |t|) := by
  have hk := BesselTransform.norm_K_imag_le_shift hx (abs_nonneg t) hδ hδpi
  rw [BesselTransform.K_imag_abs_order] at hk
  have hp : 0 ≤ SpectralKernel.K 0 (x * Real.cos δ) := BesselTransform.realK_nonneg _ _
  have hθt : -θ * t ≤ |θ| * |t| := by
    have h := neg_le_abs (θ * t)
    simpa only [abs_mul, neg_mul] using h
  rw [weightedImaginaryK, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-θ * t) * (Real.exp (-|t| * δ) * SpectralKernel.K 0 (x * Real.cos δ)) :=
      mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le
    _ = SpectralKernel.K 0 (x * Real.cos δ) * Real.exp (-θ * t - |t| * δ) := by
      rw [show -θ * t - |t| * δ = -θ * t + -|t| * δ by ring, Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hp
      apply Real.exp_le_exp.mpr
      nlinarith

theorem weightedImaginaryK_integrable {x θ : ℝ} (hx : 0 < x)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : Integrable (weightedImaginaryK x θ) := by
  let δ := (|θ| + Real.pi / 2) / 2
  have hθabs : |θ| < Real.pi / 2 := abs_lt.mpr hθ
  have hθδ : |θ| < δ := by dsimp [δ]; linarith
  have hδ : 0 ≤ δ := (abs_nonneg θ).trans hθδ.le
  have hδpi : δ < Real.pi / 2 := by dsimp [δ]; linarith
  have horder := (BesselConnection.differentiable_K_order hx).continuous
  apply ((integrable_exp_neg_abs (sub_pos.mpr hθδ)).const_mul
    (SpectralKernel.K 0 (x * Real.cos δ))).mono'
    (by unfold weightedImaginaryK; fun_prop)
  exact Eventually.of_forall (norm_weightedImaginaryK_le hx hδ hδpi hθδ)

theorem kShiftHeat_integrable {x θ : ℝ} (hx : 0 < x)
    (hθ : 0 < Real.cos θ) : Integrable (kShiftHeat x θ) := by
  have h := (kShiftFourier_integrable hx hθ 0).1
  change Integrable (fun u => kShiftFourierKernel x θ 0 u) at h
  simpa only [kShiftFourierKernel, kShiftPhase, Complex.ofReal_zero, mul_zero,
    zero_mul, Complex.exp_zero, mul_one] using h

lemma kShiftHeat_fourier (x θ w : ℝ) :
    𝓕 (kShiftHeat x θ) w = kShiftFourier x θ (2 * Real.pi * w) := by
  rw [Real.fourier_eq', kShiftFourier]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  simp only [kShiftFourierKernel, kShiftPhase, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  have he : (((-2 * Real.pi * (w * u) : ℝ) : ℂ) * Complex.I) =
      -Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) * (u : ℂ) := by push_cast; ring
  rw [he]
  exact mul_comm _ _

theorem kShiftHeat_fourier_integrable {x θ : ℝ} (hx : 0 < x)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : Integrable (𝓕 (kShiftHeat x θ)) := by
  have hi := ((weightedImaginaryK_integrable hx hθ).comp_mul_left'
    (show (2 * Real.pi : ℝ) ≠ 0 by positivity)).const_mul (2 : ℂ)
  apply hi.congr
  apply Eventually.of_forall
  intro w
  rw [kShiftHeat_fourier, kShiftFourier_eq_exp_K hx hθ]
  dsimp only [weightedImaginaryK]
  have he : -θ * (2 * Real.pi * w) = -(2 * Real.pi * w) * θ := by ring
  rw [he]
  ring

end

end Erdos287.KuznetsovRadial
