import Erdos287.BesselTransform.KContour

/-! The standard whole-line exponential K integral and its genuine contour-shift bound. -/

namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology

lemma kRotated_zero_line (x y v : ℝ) :
    kRotated x y ((v : ℂ) * Complex.I) =
      (Real.exp (-x * Real.cosh v) : ℂ) * Complex.exp ((y : ℂ) * Complex.I * (v : ℂ)) := by
  rw [kRotated, Complex.cos_mul_I, ← Complex.ofReal_cosh, Complex.exp_add]
  have he : -(x : ℂ) * (Real.cosh v : ℂ) = ((-x * Real.cosh v : ℝ) : ℂ) := by push_cast; rfl
  rw [he, ← Complex.ofReal_exp]
  congr 1
  congr 1
  ring

lemma kRotated_zero_pair (x y v : ℝ) :
    kRotated x y ((v : ℂ) * Complex.I) + kRotated x y ((-v : ℂ) * Complex.I) =
      2 * kIntegrand ((y : ℂ) * Complex.I) x v := by
  rw [show (-v : ℂ) = ((-v : ℝ) : ℂ) by push_cast; rfl,
    kRotated_zero_line, kRotated_zero_line, Real.cosh_neg]
  simp only [Complex.ofReal_neg]
  have he : (y : ℂ) * Complex.I * (-v : ℂ) = -((y : ℂ) * Complex.I * (v : ℂ)) := by ring
  rw [he, kIntegrand, Complex.cosh]
  ring

lemma integrable_kRotated_zero_line {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    Integrable (fun v : ℝ ↦ kRotated x y ((v : ℂ) * Complex.I)) := by
  have h := integrable_kRotated_line (x := x) (y := y) (δ := 0) (σ := 0)
    hx hy (by norm_num) (by linarith [Real.pi_pos]) ⟨by norm_num, le_rfl⟩
  simpa only [Complex.ofReal_zero, zero_add] using h

/-- The usual half-line K integral equals half the whole-line exponential Fourier integral. -/
theorem integral_kRotated_zero_eq_two_K {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    (∫ v : ℝ, kRotated x y ((v : ℂ) * Complex.I)) = 2 * K ((y : ℂ) * Complex.I) x := by
  let F : ℝ → ℂ := fun v ↦ kRotated x y ((v : ℂ) * Complex.I)
  have hF : Integrable F := integrable_kRotated_zero_line hx hy
  have hn : (∫ v in Ioi (0 : ℝ), F (-v)) = ∫ v in Iic (0 : ℝ), F v := by
    simpa only [neg_zero] using integral_comp_neg_Ioi (0 : ℝ) F
  calc
    _ = (∫ v in Iic (0 : ℝ), F v) + ∫ v in Ioi (0 : ℝ), F v :=
      (intervalIntegral.integral_Iic_add_Ioi hF.integrableOn hF.integrableOn).symm
    _ = ∫ v in Ioi (0 : ℝ), F (-v) + F v := by
      rw [integral_add hF.comp_neg.integrableOn hF.integrableOn, hn]
    _ = ∫ v in Ioi (0 : ℝ), 2 * kIntegrand ((y : ℂ) * Complex.I) x v := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v _
      dsimp only [F]
      simpa only [add_comm, Complex.ofReal_neg] using kRotated_zero_pair x y v
    _ = _ := by
      rw [integral_const_mul, ← integral_Ici_eq_integral_Ioi]
      rfl

lemma integral_exp_neg_cosh (a : ℝ) :
    (∫ v : ℝ, Real.exp (-a * Real.cosh v)) = 2 * SpectralKernel.K 0 a := by
  have h := integral_comp_abs (f := fun v : ℝ ↦ Real.exp (-a * Real.cosh v))
  simpa only [Real.cosh_abs, SpectralKernel.K, SpectralKernel.integrand, zero_mul,
    Real.cosh_zero, mul_one, integral_Ici_eq_integral_Ioi] using h

lemma integrable_exp_neg_cosh {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : ℝ ↦ Real.exp (-a * Real.cosh v)) := by
  have h := (integrable_kRotated_line (x := a) (y := 0) (δ := 0) (σ := 0)
    ha (by norm_num) (by norm_num) (by linarith [Real.pi_pos]) ⟨by norm_num, le_rfl⟩).norm
  simpa only [norm_kRotated, Real.cos_zero, mul_one, zero_mul, add_zero] using h

/-- The actual exponential decay in imaginary order, obtained by shifting the entire integral. -/
theorem norm_K_imag_le_shift {x y δ : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hδ : 0 ≤ δ) (hδ' : δ < Real.pi / 2) :
    ‖K ((y : ℂ) * Complex.I) x‖ ≤
      Real.exp (-y * δ) * SpectralKernel.K 0 (x * Real.cos δ) := by
  have hc : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ'⟩
  have ha : 0 < x * Real.cos δ := mul_pos hx hc
  have hshift := kRotated_contour_shift hx hy hδ hδ'
  have hwhole := integral_kRotated_zero_eq_two_K hx hy
  have hnorm : 2 * ‖K ((y : ℂ) * Complex.I) x‖ ≤
      2 * (Real.exp (-y * δ) * SpectralKernel.K 0 (x * Real.cos δ)) := by
    calc
      _ = ‖2 * K ((y : ℂ) * Complex.I) x‖ := by rw [norm_mul]; norm_num
      _ = ‖∫ v : ℝ, kRotated x y ((v : ℂ) * Complex.I)‖ := congrArg norm hwhole.symm
      _ = ‖∫ v : ℝ, kRotated x y ((-δ : ℂ) + (v : ℂ) * Complex.I)‖ := congrArg norm hshift
      _ ≤ ∫ v : ℝ, Real.exp (-y * δ) * Real.exp (-(x * Real.cos δ) * Real.cosh v) := by
        apply norm_integral_le_of_norm_le ((integrable_exp_neg_cosh ha).const_mul _)
        apply Filter.Eventually.of_forall
        intro v
        rw [show (-δ : ℂ) = ((-δ : ℝ) : ℂ) by push_cast; rfl,
          norm_kRotated, Real.cos_neg, ← Real.exp_add]
        apply le_of_eq
        congr 1
        ring
      _ = _ := by rw [integral_const_mul, integral_exp_neg_cosh]; ring
  linarith

end
end Erdos287.BesselTransform
