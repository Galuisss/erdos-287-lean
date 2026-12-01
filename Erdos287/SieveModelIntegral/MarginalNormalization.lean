import Erdos287.SieveModelIntegral.MarginalGram
import Erdos287.SieveModelIntegral.MarginalPhysical
import Erdos287.SieveModelIntegral.Normalization

/-! Exact one- and two-prime rational models for the true sieve integrals `J/L`. -/

namespace Erdos287.SieveModelIntegral

noncomputable section

open Complex MeasureTheory Filter BFMCoefficients KernelIntegrals

theorem complex_orthantMarginal (k m n : ℕ) (h δ : ℝ) (u : Fin n → ℝ) :
    (∫ v : Fin m → ℝ, (physicalKernel k h δ (Sum.elim v u) : ℂ)
      ∂positiveOrthantMeasure (Fin m)) = Complex.ofRealLI (orthantMarginal k m n h δ u) :=
  Complex.ofRealLI.integral_comp_comm _

theorem mixedMellinModel_integral_eq_scaled {k : ℕ} {δ : ℝ}
    (hk : 1 < k) (hδ : 0 < δ) (m n : ℕ) :
    (∫ st, mixedMellinModel k m n (kernelScale k δ) δ st) = (scaledSmoothMoment k δ m n : ℂ) := by
  have hh : 0 < kernelScale k δ := kernelScale_pos (by exact_mod_cast hk) hδ
  rw [mixedMellinModel_integral k m n hh δ]
  calc
    _ = ∫ u : Fin n → ℝ, Complex.ofRealLI (orthantMarginal k m n (kernelScale k δ) δ u ^ 2)
        ∂positiveOrthantMeasure (Fin n) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro u
      dsimp only
      rw [complex_orthantMarginal]
      change (orthantMarginal k m n (kernelScale k δ) δ u : ℂ) ^ 2 =
        ((orthantMarginal k m n (kernelScale k δ) δ u ^ 2 : ℝ) : ℂ)
      norm_cast
    _ = Complex.ofRealLI (∫ u : Fin n → ℝ,
        orthantMarginal k m n (kernelScale k δ) δ u ^ 2 ∂positiveOrthantMeasure (Fin n)) :=
      Complex.ofRealLI.integral_comp_comm _
    _ = _ := by rw [orthantMarginal_mass_eq_scaled hk hδ m n]; rfl

theorem mixedMellinModel_integrable (k m n : ℕ) {h : ℝ} (hh : 0 < h) (δ : ℝ) :
    Integrable (mixedMellinModel k m n h δ) := by
  have heq : mixedMellinModel k m n h δ = fun st =>
      ∑ j : (Fin m ⊕ Fin n) → Fin k, ∑ l : (Fin m ⊕ Fin n) → Fin k,
        mixedModelPairTerm h δ j l st := funext (mixedMellinModel_expand k m n h δ)
  rw [heq]
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
    mixedModelPairTerm_integrable hh δ j l

def marginalPoleModel (k m n : ℕ) (N h δ : ℝ)
    (st : ((Fin m ⊕ Fin n) → ℝ) × ((Fin m ⊕ Fin n) → ℝ)) : ℂ :=
  marginalDensity k m n h δ st.1 * marginalDensity k m n h δ st.2 *
    ∏ i : Fin n, ZetaApprox.coordinatePoleFactor
      (mellinShift N (st.1 (.inr i))) (mellinShift N (st.2 (.inr i)))

theorem scaled_marginalPoleModel_eq (k m n : ℕ) {N : ℝ} (hN : 1 < N) (h δ : ℝ)
    (st : ((Fin m ⊕ Fin n) → ℝ) × ((Fin m ⊕ Fin n) → ℝ)) :
    (Real.log N : ℂ) ^ n * marginalPoleModel k m n N h δ st = mixedMellinModel k m n h δ st := by
  have hprod : (Real.log N : ℂ) ^ n * (∏ i : Fin n, ZetaApprox.coordinatePoleFactor
      (mellinShift N (st.1 (.inr i))) (mellinShift N (st.2 (.inr i)))) =
      ∏ i : Fin n, rationalKernel (st.1 (.inr i)) (st.2 (.inr i)) := by
    calc
      _ = ∏ i : Fin n, (Real.log N : ℂ) * ZetaApprox.coordinatePoleFactor
          (mellinShift N (st.1 (.inr i))) (mellinShift N (st.2 (.inr i))) := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = _ := Finset.prod_congr rfl (fun i _ => scaled_coordinatePoleFactor_eq hN _ _)
  unfold marginalPoleModel mixedMellinModel
  calc
    _ = (marginalDensity k m n h δ st.1 * marginalDensity k m n h δ st.2) *
        ((Real.log N : ℂ) ^ n * ∏ i : Fin n, ZetaApprox.coordinatePoleFactor
          (mellinShift N (st.1 (.inr i))) (mellinShift N (st.2 (.inr i)))) := by ring
    _ = _ := by rw [hprod]

theorem normalized_marginalModel_integral {k : ℕ} {δ N : ℝ}
    (hk : 1 < k) (hδ : 0 < δ) (hN : 1 < N) (m n : ℕ) :
    (Real.log N : ℂ) ^ n * (∫ st, marginalPoleModel k m n N (kernelScale k δ) δ st) =
      (scaledSmoothMoment k δ m n : ℂ) := by
  rw [← integral_const_mul]
  simp_rw [scaled_marginalPoleModel_eq k m n hN]
  exact mixedMellinModel_integral_eq_scaled hk hδ m n

attribute [local irreducible] sieveDimension

theorem sieve_J_model_integral {N : ℝ} (hN : 1 < N) :
    (Real.log N : ℂ) ^ (sieveDimension - 1) *
      (∫ st, marginalPoleModel sieveDimension 1 (sieveDimension - 1) N sieveKernelH sieveDelta st) =
      (sieveSmoothJ : ℂ) :=
  normalized_marginalModel_integral (by have := sieveDimension_ge_26; omega)
    (by norm_num [sieveDelta]) hN 1 (sieveDimension - 1)

theorem sieve_L_model_integral {N : ℝ} (hN : 1 < N) :
    (Real.log N : ℂ) ^ (sieveDimension - 2) *
      (∫ st, marginalPoleModel sieveDimension 2 (sieveDimension - 2) N sieveKernelH sieveDelta st) =
      (sieveSmoothL : ℂ) :=
  normalized_marginalModel_integral (by have := sieveDimension_ge_26; omega)
    (by norm_num [sieveDelta]) hN 2 (sieveDimension - 2)

end

end Erdos287.SieveModelIntegral
