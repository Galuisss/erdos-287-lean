import Erdos287.KuznetsovRadial.WatsonInitial
import Erdos287.ScalarODE

/-! The full native oscillatory product identity used by the DI opposite-sign transform. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology NNReal

private theorem scalarODE_wholeLine {V f f' g g' : ℝ → ℂ} (hV : Continuous V)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hfp : ∀ t, HasDerivAt f' (V t * f t) t)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hgp : ∀ t, HasDerivAt g' (V t * g t) t)
    (h0 : f 0 = g 0) (h0p : f' 0 = g' 0) : ∀ t, f t = g t := by
  intro t
  let lo := min 0 t - 1
  let hi := max 0 t + 1
  have h0lo : lo < 0 := by dsimp [lo]; linarith [min_le_left (0 : ℝ) t]
  have htlo : lo < t := by dsimp [lo]; linarith [min_le_right (0 : ℝ) t]
  have h0hi : 0 < hi := by dsimp [hi]; linarith [le_max_left (0 : ℝ) t]
  have hthi : t < hi := by dsimp [hi]; linarith [le_max_right (0 : ℝ) t]
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (hV.norm.continuousOn (s := Icc lo hi))
  let L : ℝ≥0 := ⟨max 1 C, zero_le_one.trans (le_max_left 1 C)⟩
  have hv (s : ℝ) (hs : s ∈ Ioo lo hi) :
      LipschitzOnWith L (fun x : ℂ × ℂ => (x.2, V s * x.1)) univ := by
    apply (ScalarODE.system_lipschitz (V s) (le_max_left 1 C) ?_).lipschitzOnWith
    exact (hC (mem_image_of_mem _ ⟨hs.1.le, hs.2.le⟩)).trans (le_max_right 1 C)
  have hF (s : ℝ) (_hs : s ∈ Ioo lo hi) :
      HasDerivAt (fun s => (f s, f' s)) (f' s, V s * f s) s ∧ (f s, f' s) ∈ univ :=
    ⟨(hf s).prodMk (hfp s), mem_univ _⟩
  have hG (s : ℝ) (_hs : s ∈ Ioo lo hi) :
      HasDerivAt (fun s => (g s, g' s)) (g' s, V s * g s) s ∧ (g s, g' s) ∈ univ :=
    ⟨(hg s).prodMk (hgp s), mem_univ _⟩
  exact congrArg Prod.fst
    (ODE_solution_unique_of_mem_Ioo hv ⟨h0lo, h0hi⟩ hF hG (Prod.ext h0 h0p) ⟨htlo, hthi⟩)

/-- Watson's oscillatory integral, in the logarithmic parameter with its genuine Cauchy data. -/
theorem watsonIntegral_eq_K_product (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    watsonIntegral ν b t = BesselTransform.K ν (watsonA b t) * BesselTransform.K ν b := by
  let g : ℝ → ℂ := fun s => BesselTransform.K ν (watsonA b s) * BesselTransform.K ν b
  let gp : ℝ → ℂ := fun s => (watsonA b s : ℂ) *
    BesselConnection.firstDerivative ν (watsonA b s) * BesselTransform.K ν b
  have hg (s : ℝ) : HasDerivAt g (gp s) s := by
    have hs : 0 < watsonA b s := by unfold watsonA; positivity
    convert! ((BesselConnection.hasDerivAt_K ν hs).scomp s
      (hasDerivAt_watsonA b s)).mul_const (BesselTransform.K ν b) using 1
  have hgp (s : ℝ) : HasDerivAt gp
      (((watsonA b s : ℂ) ^ 2 + ν ^ 2) * g s) s := by
    have hs : 0 < watsonA b s := by unfold watsonA; positivity
    have hD := (BesselConnection.hasDerivAt_firstDerivative ν hs).scomp s
      (hasDerivAt_watsonA b s)
    convert! (((hasDerivAt_watsonA b s).ofReal_comp.mul hD).mul_const
      (BesselTransform.K ν b)) using 1
    simp only [g, Complex.real_smul, Function.comp_apply]
    linear_combination -(BesselTransform.K ν b) * BesselConnection.K_bessel_equation ν hs
  apply scalarODE_wholeLine (V := fun s => (watsonA b s : ℂ) ^ 2 + ν ^ 2)
    (f' := watsonFirstIntegral ν b) (g' := gp) (by unfold watsonA; fun_prop)
    (hasDerivAt_watsonIntegral ν hb) (hasDerivAt_watsonFirstIntegral_ODE ν hb) hg hgp
    ?_ ?_ t
  · simpa only [g, watsonA, Real.exp_zero, mul_one] using watsonIntegral_zero ν hb
  · rw [watsonFirstIntegral_zero ν hb]
    simp only [gp, watsonA, Real.exp_zero, mul_one]
    ring

/-- The concrete opposite-sign product kernel at arbitrary positive physical arguments. -/
def watsonProductKernel (ν : ℂ) (a b u : ℝ) : ℂ :=
  BesselTransform.K (2 * ν) (2 * Real.sqrt (a * b) * Real.cosh u) *
    Complex.exp (Complex.I * (((a - b) * Real.sinh u : ℝ) : ℂ))

private lemma watson_log_parameters {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    watsonA b (Real.log (a / b)) = a ∧
      watsonC b (Real.log (a / b)) = 2 * Real.sqrt (a * b) := by
  have hA : watsonA b (Real.log (a / b)) = a := by
    rw [watsonA, Real.exp_log (div_pos ha hb)]
    field_simp
  refine ⟨hA, ?_⟩
  have hC := watsonC_sq b (Real.log (a / b))
  rw [hA] at hC
  have hcpos : 0 < watsonC b (Real.log (a / b)) := by unfold watsonC; positivity
  nlinarith [Real.sq_sqrt (mul_nonneg ha.le hb.le), Real.sqrt_nonneg (a * b)]

private lemma watsonProductKernel_eq_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ν : ℂ) : watsonProductKernel ν a b = watsonKernel ν b (Real.log (a / b)) := by
  obtain ⟨hA, hC⟩ := watson_log_parameters ha hb
  ext u
  simp only [watsonProductKernel, watsonKernel, watsonPhase, watsonArgument, hA, hC]
  exact mul_comm _ _

/-- Absolute convergence of the full Watson product integral. -/
theorem integrable_watsonProductKernel (ν : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (watsonProductKernel ν a b) := by
  rw [watsonProductKernel_eq_log ha hb]
  exact (watson_kernels_integrable ν hb _).1

/-- The complete native K×K oscillatory product formula underlying DI (1.23). -/
theorem integral_watsonProductKernel (ν : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ u : ℝ, watsonProductKernel ν a b u) = BesselTransform.K ν a * BesselTransform.K ν b := by
  rw [watsonProductKernel_eq_log ha hb]
  change watsonIntegral ν b (Real.log (a / b)) = _
  rw [watsonIntegral_eq_K_product ν hb, (watson_log_parameters ha hb).1]

end

end Erdos287.KuznetsovRadial
