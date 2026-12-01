import Erdos287.ClassicalDI.Moments145.Analytic.Model.Tensor
import Erdos287.ClassicalDI.KernelData.Coefficients.MellinCoefficients
import Erdos287.ClassicalDI.KernelData.Integrals.Symmetry

/-! The full finite BFM tensor model is the Gram integral of the physical kernel. -/

namespace Erdos287.ClassicalDI.Moments145.Analytic.Model

noncomputable section

variable [KernelData.Profile]

open Erdos287.SieveModelIntegral

open Complex MeasureTheory Set Filter KernelData.Coefficients Erdos287.KernelIntegrals KernelData.Integrals

local instance (p : Prop) : Decidable p := Classical.propDecidable p

def admissible {k : ℕ} (h δ : ℝ) (j : Fin k → Fin k) : Prop :=
  h * ∑ i, ((j i : ℕ) + 1 : ℝ) ≤ δ

def mellinModel (k : ℕ) (h δ : ℝ) (st : (Fin k → ℝ) × (Fin k → ℝ)) : ℂ :=
  KernelData.Coefficients.kernelMellinDensity k h δ st.1 * KernelData.Coefficients.kernelMellinDensity k h δ st.2 *
    ∏ i, rationalKernel (st.1 i) (st.2 i)

def modelPairTerm {k : ℕ} (h δ : ℝ) (j l : Fin k → Fin k)
    (st : (Fin k → ℝ) × (Fin k → ℝ)) : ℂ :=
  if admissible h δ j then if admissible h δ l then
    tensorIntegrand h (fun i => (j i : ℕ)) (fun i => (l i : ℕ)) st else 0 else 0

def profilePairTerm {k : ℕ} (h δ : ℝ) (j l : Fin k → Fin k) (u : Fin k → ℝ) : ℂ :=
  if admissible h δ j then if admissible h δ l then
    ∏ i, (KernelData.Coefficients.gridFactor (j i) (u i / h) : ℂ) * (KernelData.Coefficients.gridFactor (l i) (u i / h) : ℂ) else 0 else 0

lemma mellinModel_expand (k : ℕ) (h δ : ℝ) (st : (Fin k → ℝ) × (Fin k → ℝ)) :
    mellinModel k h δ st = ∑ j : Fin k → Fin k, ∑ l : Fin k → Fin k, modelPairTerm h δ j l st := by
  unfold mellinModel KernelData.Coefficients.kernelMellinDensity
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  unfold modelPairTerm admissible tensorIntegrand coordinateIntegrand
  split_ifs <;> simp [Finset.prod_mul_distrib]

lemma physicalKernel_square_expand (k : ℕ) (h δ : ℝ) (u : Fin k → ℝ) :
    (KernelData.Integrals.physicalKernel k h δ u : ℂ) ^ 2 =
      ∑ j : Fin k → Fin k, ∑ l : Fin k → Fin k, profilePairTerm h δ j l u := by
  have hkernel : (KernelData.Integrals.physicalKernel k h δ u : ℂ) =
      ∑ j : Fin k → Fin k, if admissible h δ j then ∏ i, (KernelData.Coefficients.gridFactor (j i) (u i / h) : ℂ) else 0 := by
    have hreal : KernelData.Integrals.physicalKernel k h δ u =
        ∑ j : Fin k → Fin k, if admissible h δ j then ∏ i, KernelData.Coefficients.gridFactor (j i) (u i / h) else 0 := by
      rw [KernelData.Integrals.physicalKernel_tensor_sum]
      apply Finset.sum_congr (by ext j; simp)
      intro j _
      rfl
    rw [hreal]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> push_cast <;> rfl
  rw [hkernel, pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  unfold profilePairTerm
  split_ifs <;> simp [Finset.prod_mul_distrib]

lemma modelPairTerm_integrable {k : ℕ} {h : ℝ} (hh : 0 < h) (δ : ℝ)
    (j l : Fin k → Fin k) : Integrable (modelPairTerm h δ j l) := by
  unfold modelPairTerm
  split_ifs
  · exact tensorIntegrand_integrable hh _ _
  · exact integrable_zero _ _ _
  · exact integrable_zero _ _ _

lemma profilePairTerm_integrable {k : ℕ} {h : ℝ} (hh : 0 < h) (δ : ℝ)
    (j l : Fin k → Fin k) :
    Integrable (profilePairTerm h δ j l) (positiveOrthantMeasure (Fin k)) := by
  unfold profilePairTerm
  split_ifs
  · exact gridPair_tensor_integrable hh _ _
  · exact integrable_zero _ _ _
  · exact integrable_zero _ _ _

lemma modelPairTerm_integral {k : ℕ} {h : ℝ} (hh : 0 < h) (δ : ℝ)
    (j l : Fin k → Fin k) :
    (∫ st, modelPairTerm h δ j l st) =
      ∫ u, profilePairTerm h δ j l u ∂positiveOrthantMeasure (Fin k) := by
  unfold modelPairTerm profilePairTerm
  split_ifs
  · exact tensor_model_integral hh _ _
  · simp only [integral_zero]
  · simp only [integral_zero]

theorem mellinModel_integrable (k : ℕ) {h : ℝ} (hh : 0 < h) (δ : ℝ) :
    Integrable (mellinModel k h δ) := by
  have heq : mellinModel k h δ = fun st =>
      ∑ j : Fin k → Fin k, ∑ l : Fin k → Fin k, modelPairTerm h δ j l st :=
    funext (mellinModel_expand k h δ)
  rw [heq]
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
    modelPairTerm_integrable hh δ j l

theorem physicalKernel_square_integrable (k : ℕ) {h : ℝ} (hh : 0 < h) (δ : ℝ) :
    Integrable (fun u : Fin k → ℝ => (KernelData.Integrals.physicalKernel k h δ u : ℂ) ^ 2)
      (positiveOrthantMeasure (Fin k)) := by
  simp_rw [physicalKernel_square_expand]
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
    profilePairTerm_integrable hh δ j l

/-- Exact model evaluation for the complete finite tensor sum, including all cross terms. -/
theorem mellinModel_integral (k : ℕ) {h : ℝ} (hh : 0 < h) (δ : ℝ) :
    (∫ st, mellinModel k h δ st) =
      ∫ u : Fin k → ℝ, (KernelData.Integrals.physicalKernel k h δ u : ℂ) ^ 2 ∂positiveOrthantMeasure (Fin k) := by
  simp_rw [mellinModel_expand, physicalKernel_square_expand]
  rw [integral_finsetSum Finset.univ (fun j _ => integrable_finsetSum _ fun l _ => modelPairTerm_integrable hh δ j l),
    integral_finsetSum Finset.univ (fun j _ => integrable_finsetSum _ fun l _ => profilePairTerm_integrable hh δ j l)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum Finset.univ (fun l _ => modelPairTerm_integrable hh δ j l),
    integral_finsetSum Finset.univ (fun l _ => profilePairTerm_integrable hh δ j l)]
  exact Finset.sum_congr rfl (fun l _ => modelPairTerm_integral hh δ j l)

end

end Erdos287.ClassicalDI.Moments145.Analytic.Model
