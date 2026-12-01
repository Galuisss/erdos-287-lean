import Erdos287.ClassicalDI.Moments145.Analytic.Model.MarginalTensor
import Erdos287.SieveModelIntegral.FiniteGram
import Erdos287.ClassicalDI.KernelData.Integrals.Symmetry

/-! The actual finite tensor model for the one- and two-coordinate marginals. -/

namespace Erdos287.ClassicalDI.Moments145.Analytic.Model

noncomputable section

variable [KernelData.Profile]

open Erdos287.SieveModelIntegral

open Complex MeasureTheory Set Filter KernelData.Coefficients Erdos287.KernelIntegrals KernelData.Integrals

local instance marginalGramDecidable (p : Prop) : Decidable p := Classical.propDecidable p

def marginalAdmissible {m n k : ℕ} (h δ : ℝ) (j : (Fin m ⊕ Fin n) → Fin k) : Prop :=
  h * ∑ i, ((j i : ℕ) + 1 : ℝ) ≤ δ

def marginalDensity (k m n : ℕ) (h δ : ℝ) (s : (Fin m ⊕ Fin n) → ℝ) : ℂ :=
  ∑ j : (Fin m ⊕ Fin n) → Fin k,
    if marginalAdmissible h δ j then ∏ i, KernelData.Coefficients.mellinDensity h (j i) (s i) else 0

def mixedMellinModel (k m n : ℕ) (h δ : ℝ)
    (st : ((Fin m ⊕ Fin n) → ℝ) × ((Fin m ⊕ Fin n) → ℝ)) : ℂ :=
  marginalDensity k m n h δ st.1 * marginalDensity k m n h δ st.2 *
    ∏ i : Fin n, rationalKernel (st.1 (.inr i)) (st.2 (.inr i))

def mixedModelPairTerm {k m n : ℕ} (h δ : ℝ) (j l : (Fin m ⊕ Fin n) → Fin k)
    (st : ((Fin m ⊕ Fin n) → ℝ) × ((Fin m ⊕ Fin n) → ℝ)) : ℂ :=
  if marginalAdmissible h δ j then if marginalAdmissible h δ l then
    mixedTensorIntegrand h (fun i => (j i : ℕ)) (fun i => (l i : ℕ)) st else 0 else 0

def marginalProfile {k m n : ℕ} (h δ : ℝ) (j : (Fin m ⊕ Fin n) → Fin k) (u : Fin n → ℝ) : ℂ :=
  if marginalAdmissible h δ j then marginalTensor h (fun i => (j i : ℕ)) u else 0

lemma mixedMellinModel_expand (k m n : ℕ) (h δ : ℝ)
    (st : ((Fin m ⊕ Fin n) → ℝ) × ((Fin m ⊕ Fin n) → ℝ)) :
    mixedMellinModel k m n h δ st =
      ∑ j : (Fin m ⊕ Fin n) → Fin k, ∑ l : (Fin m ⊕ Fin n) → Fin k,
        mixedModelPairTerm h δ j l st := by
  unfold mixedMellinModel marginalDensity
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  unfold mixedModelPairTerm
  split_ifs <;> simp [mixedTensorIntegrand, mixedCoordinateIntegrand, vacantCoordinateIntegrand,
    coordinateIntegrand, Fintype.prod_sum_type, Finset.prod_mul_distrib, mul_comm, mul_left_comm, mul_assoc]

lemma mixedModelPairTerm_integrable {k m n : ℕ} {h : ℝ} (hh : 0 < h) (δ : ℝ)
    (j l : (Fin m ⊕ Fin n) → Fin k) : Integrable (mixedModelPairTerm h δ j l) := by
  unfold mixedModelPairTerm
  split_ifs
  · exact mixedTensorIntegrand_integrable hh _ _
  · exact integrable_zero _ _ _
  · exact integrable_zero _ _ _

lemma marginalProfile_pair_integrable {k m n : ℕ} {h : ℝ} (hh : 0 < h) (δ : ℝ)
    (j l : (Fin m ⊕ Fin n) → Fin k) :
    Integrable (fun u => marginalProfile h δ j u * marginalProfile h δ l u)
      (positiveOrthantMeasure (Fin n)) := by
  unfold marginalProfile
  split_ifs
  · exact marginalTensor_pair_integrable hh _ _
  · simp only [mul_zero]; exact integrable_zero _ _ _
  · simp only [zero_mul]; exact integrable_zero _ _ _
  · simp only [zero_mul]; exact integrable_zero _ _ _

lemma mixedModelPairTerm_integral {k m n : ℕ} {h : ℝ} (hh : 0 < h) (δ : ℝ)
    (j l : (Fin m ⊕ Fin n) → Fin k) :
    (∫ st, mixedModelPairTerm h δ j l st) =
      ∫ u, marginalProfile h δ j u * marginalProfile h δ l u ∂positiveOrthantMeasure (Fin n) := by
  unfold mixedModelPairTerm marginalProfile
  split_ifs
  · exact mixedTensor_model_integral hh _ _
  · simp
  · simp
  · simp

lemma marginalProfile_sum (k m n : ℕ) {h : ℝ} (hh : 0 < h) (δ : ℝ) (u : Fin n → ℝ) :
    (∑ j : (Fin m ⊕ Fin n) → Fin k, marginalProfile h δ j u) =
      ∫ v : Fin m → ℝ, (KernelData.Integrals.physicalKernel k h δ (Sum.elim v u) : ℂ)
        ∂positiveOrthantMeasure (Fin m) := by
  let F (j : (Fin m ⊕ Fin n) → Fin k) (v : Fin m → ℝ) : ℂ :=
    if marginalAdmissible h δ j then
      ∏ i : Fin m ⊕ Fin n, (KernelData.Coefficients.gridFactor (j i) (Sum.elim v u i / h) : ℂ) else 0
  have hF (j : (Fin m ⊕ Fin n) → Fin k) : Integrable (F j) (positiveOrthantMeasure (Fin m)) := by
    dsimp [F]
    split_ifs
    · exact marginalTensor_slice_integrable hh _ u
    · exact integrable_zero _ _ _
  have hkernel (v : Fin m → ℝ) : (KernelData.Integrals.physicalKernel k h δ (Sum.elim v u) : ℂ) =
      ∑ j : (Fin m ⊕ Fin n) → Fin k, F j v := by
    have hreal : KernelData.Integrals.physicalKernel k h δ (Sum.elim v u) =
        ∑ j : (Fin m ⊕ Fin n) → Fin k,
          if marginalAdmissible h δ j then ∏ i, KernelData.Coefficients.gridFactor (j i) (Sum.elim v u i / h) else 0 := by
      rw [KernelData.Integrals.physicalKernel_tensor_sum]
      apply Finset.sum_congr (by ext j; simp)
      intro j _
      rfl
    rw [hreal]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    dsimp [F]
    split_ifs <;> push_cast <;> rfl
  symm
  simp_rw [hkernel]
  rw [integral_finsetSum Finset.univ (fun j _ => hF j)]
  apply Finset.sum_congr rfl
  intro j _
  unfold F marginalProfile
  split_ifs
  · exact marginalTensor_eq_integral hh _ u
  · simp

theorem mixedMellinModel_integral (k m n : ℕ) {h : ℝ} (hh : 0 < h) (δ : ℝ) :
    (∫ st, mixedMellinModel k m n h δ st) =
      ∫ u : Fin n → ℝ,
        (∫ v : Fin m → ℝ, (KernelData.Integrals.physicalKernel k h δ (Sum.elim v u) : ℂ)
          ∂positiveOrthantMeasure (Fin m)) ^ 2 ∂positiveOrthantMeasure (Fin n) := by
  have hgram := finiteGram_integral (ν := positiveOrthantMeasure (Fin n))
    (mixedModelPairTerm h δ) (marginalProfile h δ) (mixedMellinModel k m n h δ)
    (mixedMellinModel_expand k m n h δ) (mixedModelPairTerm_integrable hh δ)
    (marginalProfile_pair_integrable hh δ) (mixedModelPairTerm_integral hh δ)
  simpa only [marginalProfile_sum k m n hh δ] using hgram

end

end Erdos287.ClassicalDI.Moments145.Analytic.Model
