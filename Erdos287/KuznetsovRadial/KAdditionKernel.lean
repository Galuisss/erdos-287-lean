import Erdos287.KuznetsovRadial.KAddition

/-! Absolute convergence and half-line normalization of the KL addition kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

theorem norm_weightedImaginaryK_product_le {x y θ α δ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hδ : 0 ≤ δ) (hδpi : δ < Real.pi / 2) (hθα : |θ| ≤ α) (hαδ : α < δ) (t : ℝ) :
    ‖weightedImaginaryK x θ t * weightedImaginaryK y θ t‖ ≤
      (SpectralKernel.K 0 (x * Real.cos δ) * SpectralKernel.K 0 (y * Real.cos δ)) *
        Real.exp (-(2 * (δ - α)) * |t|) := by
  have hθδ := hθα.trans_lt hαδ
  have hxC := BesselTransform.realK_nonneg 0 (x * Real.cos δ)
  have hyC := BesselTransform.realK_nonneg 0 (y * Real.cos δ)
  rw [norm_mul]
  calc
    _ ≤ (SpectralKernel.K 0 (x * Real.cos δ) * Real.exp (-(δ - |θ|) * |t|)) *
        (SpectralKernel.K 0 (y * Real.cos δ) * Real.exp (-(δ - |θ|) * |t|)) :=
      mul_le_mul (norm_weightedImaginaryK_le hx hδ hδpi hθδ t)
        (norm_weightedImaginaryK_le hy hδ hδpi hθδ t) (norm_nonneg _) (by positivity)
    _ = (SpectralKernel.K 0 (x * Real.cos δ) * SpectralKernel.K 0 (y * Real.cos δ)) *
        Real.exp (-(2 * (δ - |θ|)) * |t|) := by
      rw [mul_mul_mul_comm, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hxC hyC)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hθα (abs_nonneg t)]

theorem weightedImaginaryK_product_integrable {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Integrable (fun t : ℝ => weightedImaginaryK x θ t * weightedImaginaryK y θ t) := by
  let δ := (|θ| + Real.pi / 2) / 2
  have habs : |θ| < Real.pi / 2 := abs_lt.mpr hθ
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδpi : δ < Real.pi / 2 := by dsimp [δ]; linarith
  have hgap : |θ| < δ := by dsimp [δ]; linarith
  have horderX := (BesselConnection.differentiable_K_order hx).continuous
  have horderY := (BesselConnection.differentiable_K_order hy).continuous
  apply ((integrable_exp_neg_abs (show 0 < 2 * (δ - |θ|) by positivity)).const_mul
    (SpectralKernel.K 0 (x * Real.cos δ) * SpectralKernel.K 0 (y * Real.cos δ))).mono'
      (by unfold weightedImaginaryK; fun_prop)
  exact Eventually.of_forall (norm_weightedImaginaryK_product_le hx hy hδ hδpi le_rfl hgap)

private lemma weightedImaginaryK_product_exp (x y θ t : ℝ) :
    weightedImaginaryK x θ t * weightedImaginaryK y θ t =
      Complex.exp (-(((2 * θ * t : ℝ) : ℂ))) *
        (BesselTransform.K ((t : ℂ) * Complex.I) x * BesselTransform.K ((t : ℂ) * Complex.I) y) := by
  unfold weightedImaginaryK
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.exp_add,
    show -θ * t + -θ * t = -(2 * θ * t) by ring, Complex.ofReal_exp, Complex.ofReal_neg]

private lemma weightedImaginaryK_product_pair (x y θ t : ℝ) :
    weightedImaginaryK x θ t * weightedImaginaryK y θ t +
        weightedImaginaryK x θ (-t) * weightedImaginaryK y θ (-t) =
      2 * (Complex.cosh ((2 * θ * t : ℝ) : ℂ) *
        BesselTransform.K ((t : ℂ) * Complex.I) x * BesselTransform.K ((t : ℂ) * Complex.I) y) := by
  rw [weightedImaginaryK_product_exp, weightedImaginaryK_product_exp]
  simp only [Complex.ofReal_neg, neg_mul, BesselTransform.K_neg_order]
  rw [show -(((2 * θ * -t : ℝ) : ℂ)) = ((2 * θ * t : ℝ) : ℂ) by push_cast; ring,
    Complex.cosh]
  ring

/-- The positive-half-line KL addition formula with its standard `π/2` constant. -/
theorem K_imaginary_order_cosh_addition {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (∫ t in Ioi (0 : ℝ), Complex.cosh ((2 * θ * t : ℝ) : ℂ) *
      BesselTransform.K ((t : ℂ) * Complex.I) x * BesselTransform.K ((t : ℂ) * Complex.I) y) =
        (Real.pi / 2 : ℂ) * BesselTransform.K 0 (kAdditionRadius x y θ) := by
  let F : ℝ → ℂ := fun t => weightedImaginaryK x θ t * weightedImaginaryK y θ t
  have hF : Integrable F := weightedImaginaryK_product_integrable hx hy hθ
  have hn : (∫ t in Ioi (0 : ℝ), F (-t)) = ∫ t in Iic (0 : ℝ), F t := by
    simpa only [neg_zero] using integral_comp_neg_Ioi (0 : ℝ) F
  have hsplit : (∫ t : ℝ, F t) = 2 * ∫ t in Ioi (0 : ℝ),
      Complex.cosh ((2 * θ * t : ℝ) : ℂ) * BesselTransform.K ((t : ℂ) * Complex.I) x *
        BesselTransform.K ((t : ℂ) * Complex.I) y := by
    calc
      _ = (∫ t in Iic (0 : ℝ), F t) + ∫ t in Ioi (0 : ℝ), F t :=
        (intervalIntegral.integral_Iic_add_Ioi hF.integrableOn hF.integrableOn).symm
      _ = ∫ t in Ioi (0 : ℝ), F t + F (-t) := by
        rw [integral_add hF.integrableOn hF.comp_neg.integrableOn, hn, add_comm]
      _ = _ := by
        simp only [F, weightedImaginaryK_product_pair]
        rw [integral_const_mul]
  have h := K_imaginary_order_addition hx hy hθ
  change (∫ t : ℝ, F t) = _ at h
  rw [hsplit] at h
  push_cast at h ⊢
  linear_combination h / 2

end

end Erdos287.KuznetsovRadial
