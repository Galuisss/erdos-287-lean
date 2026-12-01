import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.RootFunctions
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.JointFourier

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped SchwartzMap FourierTransform

 def typeIFirstRootFourierModel {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (Q : ℕ) [NeZero Q] (c : ι → ℕ) (H : ℝ) (v rPhi : ℕ) (M τ : ℝ) : ℂ := by
  classical
  exact ∑ a ∈ S, C a * ∑ h ∈ (DIPoisson.finiteFrequencies ⌊H⌋₊).erase 0,
    (Q : ℂ)⁻¹ * (M : ℂ) * (𝓕 (twistedSchwartzPhi rPhi τ)) (M * ((h : ℝ) / Q)) *
      Kloosterman.reciprocalPhase Q (h * (c a : ℤ)) (v : ZMod Q)

 theorem finite_fourier_profile_model_integrable {ι : Type*} (E : Finset ι)
    (b : ι → ℂ) (a : ι → ℝ) (r : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M) (v : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ productWindowMellinKernel g₁ g₂ M 1 v p.1 p.2 *
      ∑ i ∈ E, b i * (M : ℂ) *
        (𝓕 (twistedSchwartzPhi r (2 * Real.pi * (p.1 - p.2)))) (M * a i)) (volume.prod volume) := by
  have hi (i : ι) := (productWindowMellinFourier_integrable r g₁ g₂ hM 1 v (a i)).const_mul (b i)
  convert integrable_finsetSum E (fun i _ ↦ hi i) using 1
  funext p
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  ring

 theorem finite_fourier_profile_mellin {ι : Type*} (E : Finset ι) (b : ι → ℂ) (a : ι → ℝ)
    (r : ℕ) (g₁ g₂ ψ : 𝓢(ℝ, ℂ)) {M v : ℝ} (hM : 0 < M) (hv : 0 < v)
    (hψ : ∀ u : ℝ, ψ u = DICutoff.schwartzPhi r (u / M) *
      g₁ (Real.log u) * star (g₂ (Real.log (u * v)))) :
    (∑ i ∈ E, b i * (𝓕 ψ) (a i)) =
      ∫ p : ℝ × ℝ, productWindowMellinKernel g₁ g₂ M 1 v p.1 p.2 *
        ∑ i ∈ E, b i * (M : ℂ) *
          (𝓕 (twistedSchwartzPhi r (2 * Real.pi * (p.1 - p.2)))) (M * a i) ∂(volume.prod volume) := by
  have hI (i : ι) := productWindowMellinFourier_integrable r g₁ g₂ hM 1 v (a i)
  have he (i : ι) : (𝓕 ψ) (a i) =
      ∫ p : ℝ × ℝ, productWindowMellinKernel g₁ g₂ M 1 v p.1 p.2 * (M : ℂ) *
        (𝓕 (twistedSchwartzPhi r (2 * Real.pi * (p.1 - p.2)))) (M * a i) ∂(volume.prod volume) := by
    rw [typeIFirstProductProfile_fourier_mellin r g₁ g₂ ψ hM hv hψ]
    exact (integral_prod _ (hI i)).symm
  simp_rw [he, ← integral_const_mul]
  rw [← integral_finsetSum E (fun i _ ↦ (hI i).const_mul (b i))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p ↦ by
    dsimp only
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    ring

attribute [local irreducible] DIPoisson.finiteFrequencies Kloosterman.reciprocalPhase

 theorem typeIFirstRootFourierModel_integrable {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (Q : ℕ) [NeZero Q] (c : ι → ℕ) (H : ℝ) (v rPhi : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ))
    {M : ℝ} (hM : 0 < M) :
    Integrable (fun p : ℝ × ℝ ↦ productWindowMellinKernel g₁ g₂ M 1 v p.1 p.2 *
      typeIFirstRootFourierModel S C Q c H v rPhi M (2 * Real.pi * (p.1 - p.2)))
        (volume.prod volume) := by
  classical
  have h := finite_fourier_profile_model_integrable (S ×ˢ (DIPoisson.finiteFrequencies ⌊H⌋₊).erase 0)
    (fun p ↦ C p.1 * (Q : ℂ)⁻¹ * Kloosterman.reciprocalPhase Q (p.2 * (c p.1 : ℤ)) (v : ZMod Q))
    (fun p ↦ (p.2 : ℝ) / Q) rPhi g₁ g₂ hM v
  convert h using 1
  funext p
  congr 1
  simp only [typeIFirstRootFourierModel, sum_product, mul_sum]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro h hh
  ring

 theorem typeIFirstRootPrincipal_profile_mellin {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (Q : ℕ) [NeZero Q] (c : ι → ℕ) (H : ℝ) (v rPhi : ℕ) (g₁ g₂ ψ : 𝓢(ℝ, ℂ))
    {M : ℝ} (hM : 0 < M) (hv : 0 < v)
    (hψ : ∀ u : ℝ, ψ u = DICutoff.schwartzPhi rPhi (u / M) *
      g₁ (Real.log u) * star (g₂ (Real.log (u * v)))) :
    typeIFirstRootPrincipal S C ψ Q c H v =
      ∫ p : ℝ × ℝ, productWindowMellinKernel g₁ g₂ M 1 v p.1 p.2 *
        typeIFirstRootFourierModel S C Q c H v rPhi M (2 * Real.pi * (p.1 - p.2))
          ∂(volume.prod volume) := by
  classical
  have h := finite_fourier_profile_mellin (S ×ˢ (DIPoisson.finiteFrequencies ⌊H⌋₊).erase 0)
    (fun p ↦ C p.1 * (Q : ℂ)⁻¹ * Kloosterman.reciprocalPhase Q (p.2 * (c p.1 : ℤ)) (v : ZMod Q))
    (fun p ↦ (p.2 : ℝ) / Q) rPhi g₁ g₂ ψ hM (by exact_mod_cast hv) hψ
  calc
    _ = ∑ p ∈ S ×ˢ (DIPoisson.finiteFrequencies ⌊H⌋₊).erase 0,
        (C p.1 * (Q : ℂ)⁻¹ * Kloosterman.reciprocalPhase Q (p.2 * (c p.1 : ℤ)) (v : ZMod Q)) *
          (𝓕 ψ) ((p.2 : ℝ) / Q) := by
      simp only [typeIFirstRootPrincipal, sum_product, mul_sum]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro h hh
      ring
    _ = _ := by
      rw [h]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p ↦ by
        dsimp only
        congr 1
        simp only [typeIFirstRootFourierModel, sum_product, mul_sum]
        apply sum_congr rfl
        intro a ha
        apply sum_congr rfl
        intro h hh
        ring

end

end Erdos287.PairPrimeMoment
