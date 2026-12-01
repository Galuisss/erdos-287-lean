import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ActualMellin
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.PrefixLabels

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

 theorem productWindowMellinKernel_short_split (g₁ g₂ : 𝓢(ℝ, ℂ)) (M v s t : ℝ) :
    productWindowMellinKernel g₁ g₂ M 1 v s t =
      productWindowMellinKernel g₁ g₂ M 1 1 s t * star (physicalLogPhase (2 * Real.pi * t) v) := by
  have h1 (a : ℝ) : physicalLogPhase a 1 = 1 := by simp only [physicalLogPhase, Real.log_one, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  simp only [productWindowMellinKernel, h1, star_one, mul_one]

 theorem finite_label_mellin_exchange {ι : Type*} (E : Finset ι) (V : Finset ℕ)
    (W : ι → ℂ) (β : ℕ → ℂ) (g₁ g₂ : 𝓢(ℝ, ℂ)) (M : ℝ)
    (F : ι → ℕ → ℂ) (G : ι → ℕ → ℝ × ℝ → ℂ)
    (hG : ∀ l ∈ E, ∀ v ∈ V, Integrable (fun p : ℝ × ℝ ↦
      productWindowMellinKernel g₁ g₂ M 1 v p.1 p.2 * G l v p) (volume.prod volume))
    (hF : ∀ l ∈ E, ∀ v ∈ V, F l v = ∫ p : ℝ × ℝ,
      productWindowMellinKernel g₁ g₂ M 1 v p.1 p.2 * G l v p ∂(volume.prod volume)) :
    (∑ l ∈ E, W l * ∑ v ∈ V, β v * F l v) =
      ∫ p : ℝ × ℝ, productWindowMellinKernel g₁ g₂ M 1 1 p.1 p.2 *
        ∑ l ∈ E, W l * ∑ v ∈ V,
          (β v * star (physicalLogPhase (2 * Real.pi * p.2) v)) * G l v p ∂(volume.prod volume) := by
  calc
    _ = ∑ l ∈ E, ∑ v ∈ V, ∫ p : ℝ × ℝ,
        W l * (β v * (productWindowMellinKernel g₁ g₂ M 1 v p.1 p.2 * G l v p)) ∂(volume.prod volume) := by
      apply sum_congr rfl
      intro l hl
      rw [mul_sum]
      apply sum_congr rfl
      intro v hv
      rw [hF l hl v hv, integral_const_mul, integral_const_mul]
    _ = ∫ p : ℝ × ℝ, ∑ l ∈ E, ∑ v ∈ V,
        W l * (β v * (productWindowMellinKernel g₁ g₂ M 1 v p.1 p.2 * G l v p)) ∂(volume.prod volume) := by
      rw [integral_finsetSum E (fun l hl ↦ integrable_finsetSum V
        (fun v hv ↦ ((hG l hl v hv).const_mul (β v)).const_mul (W l)))]
      apply sum_congr rfl
      intro l hl
      exact (integral_finsetSum V (fun v hv ↦ ((hG l hl v hv).const_mul (β v)).const_mul (W l))).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p ↦ by
        simp only [mul_sum]
        apply sum_congr rfl
        intro l hl
        apply sum_congr rfl
        intro v hv
        rw [productWindowMellinKernel_short_split]
        ring

attribute [local irreducible] sieveDimension M26 DICutoff.order

 theorem unitWFCoprimePrefixPrincipalFrequency_profile_mellin {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (hV : ∀ v ∈ V, 0 < v) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ))
    (H : ℕ → ℕ → ℕ → ℝ) (rPhi : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M)
    (hψ : ∀ v ∈ V, ∀ u : ℝ, ψ v u = DICutoff.schwartzPhi rPhi (u / M) *
      g₁ (Real.log u) * star (g₂ (Real.log (u * v)))) :
    unitWFCoprimePrefixPrincipalFrequency A e N hN f g P T S K D V β ψ H =
      ∫ p : ℝ × ℝ, productWindowMellinKernel g₁ g₂ M 1 1 p.1 p.2 *
        unitWFCoprimePrefixFrequency e N hN g P T S K D V
          (fun v ↦ β v * star (physicalLogPhase (2 * Real.pi * p.2) v))
          (fun s aux r v ↦ actualUnitSplitLabelFourierModel A e N hN f rPhi M
            (2 * Real.pi * (p.1 - p.2)) (H s aux r) s aux r v) ∂(volume.prod volume) := by
  unfold unitWFCoprimePrefixPrincipalFrequency
  simp_rw [unitWFCoprimePrefixFrequency_eq_labels]
  apply finite_label_mellin_exchange
  · intro l hl v hv
    exact actualUnitSplitLabelFourierModel_integrable A e N hN f rPhi hM _ _ _ _ v g₁ g₂
  · intro l hl v hv
    exact actualUnitSplitLabelPrincipal_profile_mellin A e N hN f rPhi hM _ _ _ _ v
      (hV v hv) g₁ g₂ (ψ v) (hψ v hv)

end

end Erdos287.PairPrimeMoment
