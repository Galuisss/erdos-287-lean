import Erdos287.RootDistributionReduction.PrefixZeroMode.ProductMellinFourier
import Erdos287.RootDistributionReduction.PrefixZeroMode.CompletedPairLinearity
import Erdos287.RootDistributionReduction.PrefixZeroMode.MovingCount

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap FourierTransform

def mellinTwistedCoefficient (s : ℝ) (β : ℕ → ℂ) (m : ℕ) : ℂ :=
  physicalLogPhase (2 * Real.pi * s) m * β m

theorem mellinTwistedCoefficient_norm (s : ℝ) (β : ℕ → ℂ) (m : ℕ) :
    ‖mellinTwistedCoefficient s β m‖ = ‖β m‖ := by
  rw [mellinTwistedCoefficient, norm_mul, physicalLogPhase_norm, one_mul]

def productWindowMellinFrequencyIntegrand (rPhi : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ))
    (M : ℝ) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (h : ℤ) (p : ℝ × ℝ) : ℂ :=
  ((𝓕 g₁) p.1 * star ((𝓕 g₂) p.2) * physicalLogPhase (2 * Real.pi * (p.1 - p.2)) M) *
    ((Nat.lcm q₁ q₂ : ℂ)⁻¹ * (M : ℂ) *
      (𝓕 (twistedSchwartzPhi rPhi (2 * Real.pi * (p.1 - p.2))))
        (M * ((h : ℝ) / (Nat.lcm q₁ q₂ : ℝ)))) *
    unitCompletedRootPair q₁ q₂ c₁ c₂ V₁ V₂
      (mellinTwistedCoefficient p.1 β₁) (mellinTwistedCoefficient p.2 β₂) h

theorem productWindowMellinFrequencyIntegrand_singletons (rPhi : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ))
    (M : ℝ) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (h : ℤ) (p : ℝ × ℝ) :
    productWindowMellinFrequencyIntegrand rPhi g₁ g₂ M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h p =
      ∑ m ∈ V₁, ∑ n ∈ V₂, (β₁ m * star (β₂ n) * (Nat.lcm q₁ q₂ : ℂ)⁻¹) *
        (productWindowMellinKernel g₁ g₂ M m n p.1 p.2 * (M : ℂ) *
          (𝓕 (twistedSchwartzPhi rPhi (2 * Real.pi * (p.1 - p.2))))
            (M * ((h : ℝ) / (Nat.lcm q₁ q₂ : ℝ)))) *
        unitCompletedRootPair q₁ q₂ c₁ c₂ {m} {n} (fun _ ↦ 1) (fun _ ↦ 1) h := by
  rw [productWindowMellinFrequencyIntegrand, unitCompletedRootPair_singletons q₁ q₂ c₁ c₂ hc₁ hc₂]
  simp only [mul_sum]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  simp only [mellinTwistedCoefficient, star_mul, productWindowMellinKernel]
  ring

theorem productWindowMellinFrequencyIntegrand_integrable (rPhi : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ))
    {M : ℝ} (hM : 0 < M) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (h : ℤ) :
    Integrable (productWindowMellinFrequencyIntegrand rPhi g₁ g₂ M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h)
      (volume.prod volume) := by
  change Integrable (fun p : ℝ × ℝ ↦ productWindowMellinFrequencyIntegrand rPhi g₁ g₂ M
    q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h p) (volume.prod volume)
  simp_rw [productWindowMellinFrequencyIntegrand_singletons rPhi g₁ g₂ M q₁ q₂ c₁ c₂ hc₁ hc₂]
  apply integrable_finsetSum
  intro m hm
  apply integrable_finsetSum
  intro n hn
  exact ((productWindowMellinFourier_integrable rPhi g₁ g₂ hM m n _).const_mul _).mul_const _

/-- The genuine original moving-window frequency, with the independent Mellin phases
placed on the two original short columns. -/
theorem productWindowUnitPairFrequency_mellin (rPhi r : ℕ) {M w₁ L₁ R₁ w₂ L₂ R₂ : ℝ}
    (hM : 0 < M) (hw₁ : 0 < w₁) (hL₁ : 0 < L₁) (hR₁ : 0 < R₁)
    (hw₂ : 0 < w₂) (hL₂ : 0 < L₂) (hR₂ : 0 < R₂)
    (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ)
    (hV₁ : ∀ m ∈ V₁, 0 < m) (hV₂ : ∀ n ∈ V₂, 0 < n) (h : ℤ) :
    productWindowUnitPairFrequency rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h =
      ∫ s : ℝ, ∫ t : ℝ, productWindowMellinFrequencyIntegrand rPhi
        (typeILogWindowSchwartz r hw₁ hL₁ hR₁) (typeILogWindowSchwartz r hw₂ hL₂ hR₂)
          M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h (s, t) := by
  let g₁ := typeILogWindowSchwartz r hw₁ hL₁ hR₁
  let g₂ := typeILogWindowSchwartz r hw₂ hL₂ hR₂
  let a : ℝ := (h : ℝ) / (Nat.lcm q₁ q₂ : ℝ)
  let F := fun m n (p : ℝ × ℝ) ↦ (β₁ m * star (β₂ n) * (Nat.lcm q₁ q₂ : ℂ)⁻¹) *
    (productWindowMellinKernel g₁ g₂ M m n p.1 p.2 * (M : ℂ) *
      (𝓕 (twistedSchwartzPhi rPhi (2 * Real.pi * (p.1 - p.2)))) (M * a)) *
    unitCompletedRootPair q₁ q₂ c₁ c₂ {m} {n} (fun _ ↦ 1) (fun _ ↦ 1) h
  have hF (m n : ℕ) : Integrable (F m n) (volume.prod volume) :=
    ((productWindowMellinFourier_integrable rPhi g₁ g₂ hM m n a).const_mul _).mul_const _
  rw [← integral_prod _ (productWindowMellinFrequencyIntegrand_integrable rPhi g₁ g₂ hM
    q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂ h)]
  calc
    _ = ∑ m ∈ V₁, ∑ n ∈ V₂, ∫ p : ℝ × ℝ, F m n p ∂(volume.prod volume) := by
      unfold productWindowUnitPairFrequency unitDoubleSchwartzFrequency
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      rw [pairProductSchwartz_fourier_mellin rPhi r hM hw₁ hL₁ hR₁ hw₂ hL₂ hR₂ m n (hV₁ m hm) (hV₂ n hn)]
      rw [← integral_prod _ (productWindowMellinFourier_integrable rPhi g₁ g₂ hM m n a)]
      dsimp only [F]
      rw [integral_mul_const, integral_const_mul]
      ring
    _ = ∫ p : ℝ × ℝ, ∑ m ∈ V₁, ∑ n ∈ V₂, F m n p ∂(volume.prod volume) := by
      rw [integral_finsetSum _ (fun m hm ↦ integrable_finsetSum _ (fun n hn ↦ hF m n))]
      apply sum_congr rfl
      intro m hm
      exact (integral_finsetSum _ (fun n hn ↦ hF m n)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p ↦
        (productWindowMellinFrequencyIntegrand_singletons rPhi g₁ g₂ M q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂ h p).symm

end

end Erdos287.PairPrimeMoment
