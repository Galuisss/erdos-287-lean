import Erdos287.SpectralProbe.LpProfilePairing
import Erdos287.SpectralProbe.SmallFrequency

/-! Explicit large-sieve estimates for the true almost-everywhere Fourier coefficients of L² vectors. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare
open scoped ComplexConjugate

theorem exceptional_large_sieve_of_lp_fourier {ι : Type*} {N : ℕ} (hN : 0 < N)
    (v : ι → Lp ℂ 2 (quotientArea N)) (hv : Orthonormal ℂ v)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (J : Finset ι) (r : ι → ℝ) (ρ : ι → ℤ → ℂ)
    (hr : ∀ j ∈ J, 0 ≤ r j ∧ r j ≤ 7 / 64)
    (hcoef : ∀ j ∈ J, ∀ n ∈ I,
      heightFourierCoefficient (surfaceL2Lift (v j)) n =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun y => (Real.sqrt y : ℂ) * ρ j n *
          (SpectralKernel.K (r j) (2 * Real.pi * ((n.natAbs : ℝ) * y)) : ℂ)) :
    ∑ j ∈ J, (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * r j) * ‖∑ n ∈ I, a n * ρ j n‖ ^ 2 ≤
      100000000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hpair (j : ι) (hj : j ∈ J) :
      inner ℂ (v j) (fixedVector hN I (fun n => conj (a n)) P hP hn0 hnP) =
        (besselAverage (r j) (probeHeight N P) : ℂ) * ∑ n ∈ I, conj (a n) * conj (ρ j n) := by
    exact surfaceL2_inner_scaledCombination_of_fourier_ae hN (v j) I (fun n => conj (a n)) hP
      (probeHeight_pos hN hP) hn0 hnP (fun s => SpectralKernel.K (r j) (2 * Real.pi * s)) (ρ j) (hcoef j hj)
  have h := exceptional_large_sieve_of_pairing hN I (fun n => conj (a n)) hP hn0 hnP
    J v hv r (fun j n => conj (ρ j n)) hr hpair
  have heq (j : ι) : (∑ n ∈ I, conj (a n) * conj (ρ j n)) = conj (∑ n ∈ I, a n * ρ j n) := by
    simp only [map_sum, map_mul]
  simpa only [heq, Complex.norm_conj] using h

theorem smallFrequency_large_sieve_of_lp_fourier {ι : Type*} {N : ℕ} (hN : 0 < N)
    (v : ι → Lp ℂ 2 (quotientArea N)) (hv : Orthonormal ℂ v)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (J : Finset ι) (t : ι → ℝ) (ρ : ι → ℤ → ℂ) (ht : ∀ j ∈ J, |t j| ≤ 10)
    (hcoef : ∀ j ∈ J, ∀ n ∈ I,
      heightFourierCoefficient (surfaceL2Lift (v j)) n =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun y => (Real.sqrt y : ℂ) * ρ j n *
          (BesselTransform.kCosine (t j) (2 * Real.pi * ((n.natAbs : ℝ) * y)) : ℂ)) :
    ∑ j ∈ J, ‖∑ n ∈ I, a n * ρ j n‖ ^ 2 ≤
      Real.exp 300000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hpair (j : ι) (hj : j ∈ J) :
      inner ℂ (v j) (lowVector hN I (fun n => conj (a n)) P hP hn0 hnP) =
        (regularAverage (t j) 10000 : ℂ) * ∑ n ∈ I, conj (a n) * conj (ρ j n) := by
    exact surfaceL2_inner_scaledCombination_of_fourier_ae hN (v j) I (fun n => conj (a n)) hP
      (by norm_num : (0 : ℝ) < 10000) hn0 hnP
      (fun s => BesselTransform.kCosine (t j) (2 * Real.pi * s)) (ρ j) (hcoef j hj)
  have h := smallFrequency_large_sieve_of_pairing hN I (fun n => conj (a n)) hP hn0 hnP
    J v hv t (fun j n => conj (ρ j n)) ht hpair
  have heq (j : ι) : (∑ n ∈ I, conj (a n) * conj (ρ j n)) = conj (∑ n ∈ I, a n * ρ j n) := by
    simp only [map_sum, map_mul]
  simpa only [heq, Complex.norm_conj] using h

end

end Erdos287.SpectralProbe
