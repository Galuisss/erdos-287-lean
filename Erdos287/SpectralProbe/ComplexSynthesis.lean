module

public import Erdos287.SpectralProbe.ComplexPairing
public import Erdos287.SpectralProbe.Chirped

/-! Finite actual L² synthesis paired with complex logarithmic probes. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set PoincareBound MaassPoincare
open scoped ComplexConjugate

theorem surfaceL2_inner_complexScaledCombination_of_fourier_ae {N : ℕ} (hN : 0 < N)
    (v : Lp ℂ 2 (quotientArea N)) (I : Finset ℤ) (a : ℤ → ℂ)
    (g : ℝ → ℂ) (hg : Continuous g) {P l U : ℝ} (hP : 0 < P) (hl : 0 < l)
    (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (k : ℝ → ℝ) (ρ : ℤ → ℂ)
    (hcoef : ∀ n ∈ I, heightFourierCoefficient (surfaceL2Lift v) n =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y => (Real.sqrt y : ℂ) * ρ n * (k ((n.natAbs : ℝ) * y) : ℂ)) :
    inner ℂ v (scaledCombinationL2 hN I a g hg hl hP hcut hn0 hnP) =
      complexProbeAverage g k * ∑ n ∈ I, a n * conj (ρ n) := by
  have hcont : ∀ n ∈ I, Continuous (scaledProfile g n) := fun n _ => sqrtProfile_continuous hg _
  have hheight := scaledProfile_heightSupport I hl hP hcut hn0 hnP
  have heq := combinationL2_eq_sum hN I a (scaledProfile g) hcont
    (div_pos hl (mul_pos (by norm_num : (0 : ℝ) < 2) hP)) hheight
  change scaledCombinationL2 hN I a g hg hl hP hcut hn0 hnP = _ at heq
  rw [heq, inner_sum]
  simp_rw [inner_smul_right]
  calc
    _ = ∑ n : I, a n * (conj (ρ n) * complexProbeAverage g k) := by
      apply Finset.sum_congr rfl
      intro n _
      congr 1
      exact surfaceL2_inner_complexScaledPoincare_of_fourier_ae hN v n g hg hl hcut k (ρ n)
        (hn0 n n.property) (hcoef n n.property)
    _ = complexProbeAverage g k * ∑ n : I, a n * conj (ρ n) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ = _ := by rw [Finset.sum_coe_sort I (fun n => a n * conj (ρ n))]

end

end Erdos287.SpectralProbe
