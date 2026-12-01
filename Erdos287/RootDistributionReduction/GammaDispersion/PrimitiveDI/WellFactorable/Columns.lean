import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FibreEnergy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ReciprocalSquare
import Erdos287.RootDistributionReduction.TypeIISharedShort.Energy.Carriers
import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.Phase

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def sharedShortFourierColumn (β : ℕ → ℂ) (τ z y : ℝ) (n h : ℕ) : ℂ :=
  β n * physicalLogPhase τ n *
    Complex.exp (Complex.I * (((-2 * Real.pi * ((h : ℝ) * z + (n : ℝ) * y) : ℝ)) : ℂ))

theorem sharedShortFourierColumn_norm (β : ℕ → ℂ) (τ z y : ℝ) (n h : ℕ) :
    ‖sharedShortFourierColumn β τ z y n h‖ = ‖β n‖ := by
  simp only [sharedShortFourierColumn, norm_mul, physicalLogPhase_norm, mul_one, Complex.norm_exp,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
    sub_zero, Real.exp_zero]

def sharedShortPairWeight (β : ℕ → ℂ) (τ z y : ℝ) (n n' : ℕ) (p : ℕ × ℕ) : ℂ :=
  sharedShortFourierColumn β τ z y n p.1 * star (sharedShortFourierColumn β τ z y n' p.2)

def sharedShortDetColumn (H : Finset ℕ) (J : ℕ) (β : ℕ → ℂ) (τ z y : ℝ)
    (n n' : ℕ) (scale w : ℤ) : ℂ :=
  finiteFrequencyCoefficient (typeIISharedPairs H J)
    (fun p : ℕ × ℕ ↦ scale * typeIISharedDeterminant n n' p) (sharedShortPairWeight β τ z y n n') w

def sharedShortProductColumn (N H : Finset ℕ) (D J : ℕ) (β : ℕ → ℂ) (τ z y : ℝ)
    (scale : ℤ) (k : ℕ) (w : ℤ) : ℂ :=
  ∑ p ∈ primitiveProductFibre (typeIISharedPairs N D) k,
    sharedShortDetColumn H J β τ z y p.1 p.2 scale w

theorem sharedShort_scaled_collisions (H : Finset ℕ) (J n n' : ℕ) (scale : ℤ) (hscale : scale ≠ 0) :
    finiteFrequencyCollisions (typeIISharedPairs H J)
      (fun p : ℕ × ℕ ↦ scale * typeIISharedDeterminant n n' p) = typeIISharedCollisions H J n n' := by
  ext p
  simp only [finiteFrequencyCollisions, typeIISharedCollisions, mem_filter]
  constructor
  · rintro ⟨hp, he⟩
    exact ⟨hp, mul_left_cancel₀ hscale he⟩
  · rintro ⟨hp, he⟩
    exact ⟨hp, congrArg (fun x : ℤ ↦ scale * x) he⟩

theorem sharedShortDetColumn_energy_le (H : Finset ℕ) (J : ℕ) (β : ℕ → ℂ) (τ z y : ℝ)
    (n n' : ℕ) (scale : ℤ) (hscale : scale ≠ 0) (W : Finset ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hn : ‖β n‖ ≤ B) (hn' : ‖β n'‖ ≤ B) :
    (∑ w ∈ W, ‖sharedShortDetColumn H J β τ z y n n' scale w‖ ^ 2) ≤
      B ^ 4 * ((typeIISharedCollisions H J n n').card : ℝ) := by
  have he := finiteFrequencyCoefficient_energy_le (typeIISharedPairs H J)
    (fun p : ℕ × ℕ ↦ scale * typeIISharedDeterminant n n' p)
    (sharedShortPairWeight β τ z y n n') W (B ^ 2) (fun p hp ↦ by
      simp only [sharedShortPairWeight, norm_mul, norm_star, sharedShortFourierColumn_norm]
      exact (mul_le_mul hn hn' (norm_nonneg _) hB).trans_eq (pow_two B).symm)
  simpa only [sharedShortDetColumn, sharedShort_scaled_collisions H J n n' scale hscale, ← pow_mul,
    show (2 : ℕ) * 2 = 4 from rfl] using he

end

end Erdos287.PairPrimeMoment
