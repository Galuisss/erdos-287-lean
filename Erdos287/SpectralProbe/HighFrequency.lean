import Erdos287.SpectralProbe.ComplexSynthesis
import Erdos287.BesselConnection.ImaginaryGamma
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! The actual fixed-level regular spectral bound on a unit high-frequency interval. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare
open scoped ComplexConjugate

lemma complexProbeAverage_eq_highPhysicalAverage (t τ : ℝ) :
    complexProbeAverage (chirpedProbe τ (1 / 1000)) (fun s => BesselTransform.kCosine t (2 * Real.pi * s)) =
      highPhysicalAverage t τ := by
  unfold complexProbeAverage highPhysicalAverage
  rw [highChirpedProbe_eq]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  dsimp only
  rw [BesselTransform.K_imag_eq_kCosine]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
  ring

theorem chirpedVector_inner_of_fourier_ae {N : ℕ} (hN : 0 < N)
    (v : Lp ℂ 2 (quotientArea N)) (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (t τ : ℝ) (ρ : ℤ → ℂ)
    (hcoef : ∀ n ∈ I, heightFourierCoefficient (surfaceL2Lift v) n =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y => (Real.sqrt y : ℂ) * ρ n * (BesselTransform.kCosine t (2 * Real.pi * ((n.natAbs : ℝ) * y)) : ℂ)) :
    inner ℂ v (chirpedVector hN I a P hP hn0 hnP τ) =
      highPhysicalAverage t τ * ∑ n ∈ I, a n * conj (ρ n) := by
  have h := surfaceL2_inner_complexScaledCombination_of_fourier_ae hN v I a (chirpedProbe τ (1 / 1000))
    (chirpedProbe_continuous τ (by norm_num)) hP (by norm_num : (0 : ℝ) < 1 / 1000)
    (fun s hs => chirpedProbe_support τ (by norm_num : (0 : ℝ) < 1 / 1000) hs)
    hn0 hnP (fun s => BesselTransform.kCosine t (2 * Real.pi * s)) ρ hcoef
  simpa only [complexProbeAverage_eq_highPhysicalAverage, chirpedVector] using h

theorem unit_high_large_sieve_of_lp_fourier {ι : Type*} {N : ℕ} (hN : 0 < N)
    (v : ι → Lp ℂ 2 (quotientArea N)) (hv : Orthonormal ℂ v)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (J : Finset ι) (t : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (ht : ∀ j ∈ J, 10 ≤ t j ∧ |τ - t j| ≤ 1 / 2) (ρ : ι → ℤ → ℂ)
    (hcoef : ∀ j ∈ J, ∀ n ∈ I,
      heightFourierCoefficient (surfaceL2Lift (v j)) n =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun y => (Real.sqrt y : ℂ) * ρ j n *
          (BesselTransform.kCosine (t j) (2 * Real.pi * ((n.natAbs : ℝ) * y)) : ℂ)) :
    ∑ j ∈ J, ‖∑ n ∈ I, a n * ρ j n‖ ^ 2 / Real.cosh (Real.pi * t j) ≤
      1000000 * (1 + τ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let F := chirpedVector hN I (fun n => conj (a n)) P hP hn0 hnP τ
  have hterm (j : ι) (hj : j ∈ J) :
      ‖∑ n ∈ I, a n * ρ j n‖ ^ 2 / Real.cosh (Real.pi * t j) ≤
        (25 * (1 + τ)) * ‖inner ℂ (v j) F‖ ^ 2 := by
    have hp := chirpedVector_inner_of_fourier_ae hN (v j) I (fun n => conj (a n)) hP hn0 hnP
      (t j) τ (ρ j) (hcoef j hj)
    have heq : (∑ n ∈ I, conj (a n) * conj (ρ j n)) = conj (∑ n ∈ I, a n * ρ j n) := by
      simp only [map_sum, map_mul]
    have hnorm : ‖inner ℂ (v j) F‖ ^ 2 =
        ‖highPhysicalAverage (t j) τ‖ ^ 2 * ‖∑ n ∈ I, a n * ρ j n‖ ^ 2 := by
      rw [show inner ℂ (v j) F = _ from hp, norm_mul, heq, Complex.norm_conj, mul_pow]
    have hA := highPhysicalAverage_weighted_sq_lower (ht j hj).1 (ht j hj).2
    have hbase := (div_le_iff₀ (by linarith [(ht j hj).1] : 0 < 1 + t j)).mp hA
    have hm : (9 / 100 : ℝ) * ‖∑ n ∈ I, a n * ρ j n‖ ^ 2 ≤
        Real.cosh (Real.pi * t j) * ‖inner ℂ (v j) F‖ ^ 2 * (1 + t j) := by
      rw [hnorm]
      convert mul_le_mul_of_nonneg_right hbase (sq_nonneg ‖∑ n ∈ I, a n * ρ j n‖) using 1 <;> ring
    have hconst : (100 / 9 : ℝ) * (1 + t j) ≤ 25 * (1 + τ) := by
      have hh := (abs_le.mp (ht j hj).2).1
      linarith
    apply (div_le_iff₀ (Real.cosh_pos _)).mpr
    calc
      _ ≤ ((100 / 9 : ℝ) * (1 + t j)) * ‖inner ℂ (v j) F‖ ^ 2 * Real.cosh (Real.pi * t j) := by
        nlinarith only [hm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hconst (sq_nonneg _)) (Real.cosh_pos _).le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmass : 0 ≤ (1 + τ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by positivity
  calc
    _ ≤ ∑ j ∈ J, (25 * (1 + τ)) * ‖inner ℂ (v j) F‖ ^ 2 := Finset.sum_le_sum hterm
    _ = (25 * (1 + τ)) * ∑ j ∈ J, ‖inner ℂ (v j) F‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (25 * (1 + τ)) * ‖F‖ ^ 2 := mul_le_mul_of_nonneg_left (hv.sum_inner_products_le F) (by positivity)
    _ ≤ (25 * (1 + τ)) * (14000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) := by
      have hh := chirpedVector_norm_sq_le hN I (fun n => conj (a n)) P hP hn0 hnP τ
      simp only [Complex.norm_conj] at hh
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    _ = 350000 * ((1 + τ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) := by ring
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (by norm_num : (350000 : ℝ) ≤ 1000000) hmass

end

end Erdos287.SpectralProbe
