import Erdos287.RootDistributionReduction.PrefixZeroMode.ProductMellinFrequency
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.Costs.GraphEnergy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap FourierTransform

def maskedMellinMatrix (mask : ℕ → ℕ → Prop) (β γ : ℕ → ℂ) (s t : ℝ) (m n : ℕ) : ℂ :=
  if mask m n then mellinTwistedCoefficient s β m * star (mellinTwistedCoefficient t γ n) else 0

theorem maskedMellinMatrix_norm_sq (mask : ℕ → ℕ → Prop) (β γ : ℕ → ℂ) (s t : ℝ) (m n : ℕ) :
    ‖maskedMellinMatrix mask β γ s t m n‖ ^ 2 = if mask m n then ‖β m‖ ^ 2 * ‖γ n‖ ^ 2 else 0 := by
  unfold maskedMellinMatrix
  split_ifs <;> simp only [norm_mul, norm_star, mellinTwistedCoefficient_norm, mul_pow, norm_zero,
    zero_pow (by decide : 2 ≠ 0)]

theorem maskedMellinMatrix_energy_le (mask : ℕ → ℕ → Prop) (β γ : ℕ → ℂ) (s t : ℝ)
    (I J : Finset ℕ) (d : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hmask : ∀ m ∈ I, ∀ n ∈ J, mask m n → m = n + d)
    (hγ : ∀ n ∈ J, ‖γ n‖ ^ 2 ≤ E) :
    (∑ m ∈ I, ∑ n ∈ J, ‖maskedMellinMatrix mask β γ s t m n‖ ^ 2) ≤ E * ∑ m ∈ I, ‖β m‖ ^ 2 := by
  have hgraph : ∀ m ∈ I, ∀ n ∈ J, maskedMellinMatrix mask β γ s t m n ≠ 0 → m = n + d := by
    intro m hm n hn hW
    have hp : mask m n := by
      by_contra hp
      exact hW (by simp only [maskedMellinMatrix, if_neg hp])
    exact hmask m hm n hn hp
  have hpoint : ∀ m ∈ I, ∀ n ∈ J,
      ‖maskedMellinMatrix mask β γ s t m n‖ ^ 2 ≤ 1 * ‖β m‖ ^ 2 * ‖γ n‖ ^ 2 := by
    intro m hm n hn
    rw [maskedMellinMatrix_norm_sq, one_mul]
    split_ifs
    · exact le_rfl
    · positivity
  simpa only [one_mul] using graph_matrix_energy_le I J _ β γ d 1 E (by norm_num) hE hgraph hpoint hγ

theorem productWindowMellinKernel_pair_split (g₁ g₂ : 𝓢(ℝ, ℂ)) (M m n s t : ℝ) :
    productWindowMellinKernel g₁ g₂ M m n s t =
      productWindowMellinKernel g₁ g₂ M 1 1 s t *
        physicalLogPhase (2 * Real.pi * s) m * star (physicalLogPhase (2 * Real.pi * t) n) := by
  have h1 (a : ℝ) : physicalLogPhase a 1 = 1 := by
    simp only [physicalLogPhase, Real.log_one, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  simp only [productWindowMellinKernel, h1, star_one, mul_one]

def commonProductMellinProfile (rPhi : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) (M : ℝ) (q : ℕ) (h : ℤ)
    (p : ℝ × ℝ) : ℂ :=
  productWindowMellinKernel g₁ g₂ M 1 1 p.1 p.2 * (M : ℂ) * (q : ℂ)⁻¹ *
    (𝓕 (twistedSchwartzPhi rPhi (2 * Real.pi * (p.1 - p.2)))) (M * ((h : ℝ) / (q : ℝ)))

end

end Erdos287.PairPrimeMoment
