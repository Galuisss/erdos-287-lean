import Erdos287.ClassicalDI.Moments145.Analytic.Model.MarginalCoordinate

/-! Exact mixed tensor model for removed and retained coordinates. -/

namespace Erdos287.ClassicalDI.Moments145.Analytic.Model

noncomputable section

variable [KernelData.Profile]

open Erdos287.SieveModelIntegral

open Complex MeasureTheory Set KernelData.Coefficients

def mixedCoordinateIntegrand {m n : ℕ} (h : ℝ) (j l : (Fin m ⊕ Fin n) → ℕ)
    (i : Fin m ⊕ Fin n) (st : ℝ × ℝ) : ℂ :=
  match i with
  | .inl _ => vacantCoordinateIntegrand h (j i) (l i) st
  | .inr _ => coordinateIntegrand h (j i) (l i) st

def mixedTensorIntegrand {m n : ℕ} (h : ℝ) (j l : (Fin m ⊕ Fin n) → ℕ)
    (st : ((Fin m ⊕ Fin n) → ℝ) × ((Fin m ⊕ Fin n) → ℝ)) : ℂ :=
  ∏ i, mixedCoordinateIntegrand h j l i (st.1 i, st.2 i)

lemma mixedCoordinateIntegrand_integrable {m n : ℕ} {h : ℝ} (hh : 0 < h)
    (j l : (Fin m ⊕ Fin n) → ℕ) (i : Fin m ⊕ Fin n) :
    Integrable (mixedCoordinateIntegrand h j l i) := by
  cases i with
  | inl i => exact vacantCoordinateIntegrand_integrable hh _ _
  | inr i => exact coordinateIntegrand_integrable hh _ _

theorem mixedTensorIntegrand_integrable {m n : ℕ} {h : ℝ} (hh : 0 < h)
    (j l : (Fin m ⊕ Fin n) → ℕ) : Integrable (mixedTensorIntegrand h j l) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m ⊕ Fin n)
  have hmp := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m ⊕ Fin n)
  apply (hmp.integrable_comp_emb e.measurableEmbedding).mp
  have hi := Integrable.fintype_prod (fun i => mixedCoordinateIntegrand_integrable hh j l i)
  rw [← volume_pi] at hi
  simpa only [mixedTensorIntegrand, Function.comp_def, e, MeasurableEquiv.arrowProdEquivProdArrow,
    MeasurableEquiv.coe_mk, Equiv.arrowProdEquivProdArrow_apply, Prod.mk.eta] using hi

theorem marginalTensor_pair_integrable {m n : ℕ} {h : ℝ} (hh : 0 < h)
    (j l : (Fin m ⊕ Fin n) → ℕ) :
    Integrable (fun u : Fin n → ℝ => marginalTensor h j u * marginalTensor h l u)
      (positiveOrthantMeasure (Fin n)) := by
  have heq : (fun u : Fin n → ℝ => marginalTensor h j u * marginalTensor h l u) =
      fun u => ((∏ i : Fin m, (KernelData.Coefficients.smoothPrimitive h (j (.inl i)) 0 : ℂ)) *
          (∏ i : Fin m, (KernelData.Coefficients.smoothPrimitive h (l (.inl i)) 0 : ℂ))) *
        ∏ i : Fin n, (KernelData.Coefficients.gridFactor (j (.inr i)) (u i / h) : ℂ) * (KernelData.Coefficients.gridFactor (l (.inr i)) (u i / h) : ℂ) := by
    funext u
    unfold marginalTensor
    rw [Finset.prod_mul_distrib]
    ring
  rw [heq]
  exact (gridPair_tensor_integrable hh (fun i : Fin n => j (.inr i))
    (fun i : Fin n => l (.inr i))).const_mul _

/-- The full mixed rational model equals the Gram product of the actual marginal tensors. -/
theorem mixedTensor_model_integral {m n : ℕ} {h : ℝ} (hh : 0 < h)
    (j l : (Fin m ⊕ Fin n) → ℕ) :
    (∫ st, mixedTensorIntegrand h j l st) =
      ∫ u : Fin n → ℝ, marginalTensor h j u * marginalTensor h l u
        ∂positiveOrthantMeasure (Fin n) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m ⊕ Fin n)
  have hmp := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m ⊕ Fin n)
  rw [← hmp.integral_comp' (mixedTensorIntegrand h j l)]
  change (∫ x : (Fin m ⊕ Fin n) → ℝ × ℝ,
    ∏ i, mixedCoordinateIntegrand h j l i (x i)) = _
  rw [integral_fintype_prod_volume_eq_prod, Fintype.prod_sum_type]
  simp only [mixedCoordinateIntegrand]
  simp_rw [vacantCoordinateIntegrand_integral hh, coordinateIntegrand, one_coordinate_model_integral hh]
  have heq : (fun u : Fin n → ℝ => marginalTensor h j u * marginalTensor h l u) =
      fun u => (∏ i : Fin m, (KernelData.Coefficients.smoothPrimitive h (j (.inl i)) 0 : ℂ) *
          (KernelData.Coefficients.smoothPrimitive h (l (.inl i)) 0 : ℂ)) *
        ∏ i : Fin n, (KernelData.Coefficients.gridFactor (j (.inr i)) (u i / h) : ℂ) * (KernelData.Coefficients.gridFactor (l (.inr i)) (u i / h) : ℂ) := by
    funext u
    unfold marginalTensor
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  have hprod : (∫ u : Fin n → ℝ, ∏ i : Fin n,
      (KernelData.Coefficients.gridFactor (j (.inr i)) (u i / h) : ℂ) * (KernelData.Coefficients.gridFactor (l (.inr i)) (u i / h) : ℂ)
        ∂positiveOrthantMeasure (Fin n)) =
      ∏ i : Fin n, ∫ u in Ioi (0 : ℝ),
        (KernelData.Coefficients.gridFactor (j (.inr i)) (u / h) : ℂ) * (KernelData.Coefficients.gridFactor (l (.inr i)) (u / h) : ℂ) :=
    integral_fintype_prod_eq_prod
      (μ := fun _ : Fin n => volume.restrict (Ioi (0 : ℝ)))
      (fun i u => (KernelData.Coefficients.gridFactor (j (.inr i)) (u / h) : ℂ) * (KernelData.Coefficients.gridFactor (l (.inr i)) (u / h) : ℂ))
  rw [heq, integral_const_mul, hprod]

end

end Erdos287.ClassicalDI.Moments145.Analytic.Model
