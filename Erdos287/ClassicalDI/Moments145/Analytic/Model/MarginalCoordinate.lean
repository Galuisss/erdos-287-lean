import Erdos287.ClassicalDI.Moments145.Analytic.Model.Tensor

/-! The inactive coordinate model for the single- and double-prime marginals. -/

namespace Erdos287.ClassicalDI.Moments145.Analytic.Model

noncomputable section

variable [KernelData.Profile]

open Erdos287.SieveModelIntegral

open Complex MeasureTheory Set Filter KernelData.Coefficients

theorem gridFactor_integrable {h : ℝ} (hh : 0 < h) (j : ℕ) :
    Integrable (fun u : ℝ => KernelData.Coefficients.gridFactor j (u / h)) (volume.restrict (Ioi 0)) := by
  have hi : Integrable (KernelData.Coefficients.extendedFactor h j) volume :=
    (KernelData.Coefficients.extendedFactor_contDiff hh j (n := 0)).continuous.integrable_of_hasCompactSupport
      (KernelData.Coefficients.extendedFactor_hasCompactSupport hh j)
  apply (hi.restrict (s := Ioi (0 : ℝ))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact KernelData.Coefficients.extendedFactor_eq_gridFactor hh j hu.le

theorem primitive_zero_grid_integral {h : ℝ} (hh : 0 < h) (j : ℕ) :
    (∫ u in Ioi (0 : ℝ), (KernelData.Coefficients.gridFactor j (u / h) : ℂ)) = (KernelData.Coefficients.smoothPrimitive h j 0 : ℂ) := by
  calc
    _ = ∫ u in Ioi (0 : ℝ), Complex.ofRealLI (KernelData.Coefficients.gridFactor j (u / h)) := rfl
    _ = Complex.ofRealLI (∫ u in Ioi (0 : ℝ), KernelData.Coefficients.gridFactor j (u / h)) :=
      Complex.ofRealLI.integral_comp_comm _
    _ = _ := by rw [← integral_Ici_eq_integral_Ioi, ← KernelData.Coefficients.smoothPrimitive_eq_tailIntegral hh j (le_refl 0)]; rfl

theorem integral_mellinDensity {h : ℝ} (hh : 0 < h) (j : ℕ) :
    (∫ s, KernelData.Coefficients.mellinDensity h j s) = (KernelData.Coefficients.smoothPrimitive h j 0 : ℂ) := by
  simpa only [KernelData.Coefficients.mellinExponential, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] using
    (KernelData.Coefficients.smoothPrimitive_mellin_inverse hh j 0).symm

def vacantCoordinateIntegrand (h : ℝ) (j l : ℕ) (st : ℝ × ℝ) : ℂ :=
  KernelData.Coefficients.mellinDensity h j st.1 * KernelData.Coefficients.mellinDensity h l st.2

theorem vacantCoordinateIntegrand_integrable {h : ℝ} (hh : 0 < h) (j l : ℕ) :
    Integrable (vacantCoordinateIntegrand h j l) :=
  (KernelData.Coefficients.mellinDensity_integrable hh j).mul_prod (KernelData.Coefficients.mellinDensity_integrable hh l)

theorem vacantCoordinateIntegrand_integral {h : ℝ} (hh : 0 < h) (j l : ℕ) :
    (∫ st, vacantCoordinateIntegrand h j l st) =
      (KernelData.Coefficients.smoothPrimitive h j 0 : ℂ) * (KernelData.Coefficients.smoothPrimitive h l 0 : ℂ) := by
  change (∫ st : ℝ × ℝ, KernelData.Coefficients.mellinDensity h j st.1 * KernelData.Coefficients.mellinDensity h l st.2) = _
  calc
    _ = (∫ s, KernelData.Coefficients.mellinDensity h j s) * ∫ t, KernelData.Coefficients.mellinDensity h l t := integral_prod_mul _ _
    _ = _ := by rw [integral_mellinDensity hh j, integral_mellinDensity hh l]

def marginalTensor {m n : ℕ} (h : ℝ) (j : (Fin m ⊕ Fin n) → ℕ) (u : Fin n → ℝ) : ℂ :=
  (∏ i : Fin m, (KernelData.Coefficients.smoothPrimitive h (j (.inl i)) 0 : ℂ)) *
    ∏ i : Fin n, (KernelData.Coefficients.gridFactor (j (.inr i)) (u i / h) : ℂ)

theorem marginalTensor_eq_integral {m n : ℕ} {h : ℝ} (hh : 0 < h)
    (j : (Fin m ⊕ Fin n) → ℕ) (u : Fin n → ℝ) :
    (∫ v : Fin m → ℝ,
      ∏ i : Fin m ⊕ Fin n, (KernelData.Coefficients.gridFactor (j i) (Sum.elim v u i / h) : ℂ)
        ∂positiveOrthantMeasure (Fin m)) = marginalTensor h j u := by
  simp_rw [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hprod : (∫ v : Fin m → ℝ, ∏ i, (KernelData.Coefficients.gridFactor (j (.inl i)) (v i / h) : ℂ)
        ∂positiveOrthantMeasure (Fin m)) =
      ∏ i : Fin m, ∫ v in Ioi (0 : ℝ), (KernelData.Coefficients.gridFactor (j (.inl i)) (v / h) : ℂ) :=
    integral_fintype_prod_eq_prod
      (μ := fun _ : Fin m => volume.restrict (Ioi (0 : ℝ)))
      (fun i v => (KernelData.Coefficients.gridFactor (j (.inl i)) (v / h) : ℂ))
  rw [integral_mul_const, hprod]
  simp_rw [primitive_zero_grid_integral hh]
  rfl

theorem marginalTensor_slice_integrable {m n : ℕ} {h : ℝ} (hh : 0 < h)
    (j : (Fin m ⊕ Fin n) → ℕ) (u : Fin n → ℝ) :
    Integrable (fun v : Fin m → ℝ =>
      ∏ i : Fin m ⊕ Fin n, (KernelData.Coefficients.gridFactor (j i) (Sum.elim v u i / h) : ℂ))
        (positiveOrthantMeasure (Fin m)) := by
  have hi : Integrable (fun v : Fin m → ℝ =>
      ∏ i : Fin m, (KernelData.Coefficients.gridFactor (j (.inl i)) (v i / h) : ℂ))
        (positiveOrthantMeasure (Fin m)) :=
    Integrable.fintype_prod (fun i => (gridFactor_integrable hh (j (.inl i))).ofReal)
  simpa only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr] using
    hi.mul_const (∏ i : Fin n, (KernelData.Coefficients.gridFactor (j (.inr i)) (u i / h) : ℂ))

end

end Erdos287.ClassicalDI.Moments145.Analytic.Model
