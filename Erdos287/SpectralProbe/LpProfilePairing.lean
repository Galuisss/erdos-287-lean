module

public import Erdos287.SpectralProbe.LpPairing

/-! Exact probe transforms from almost-everywhere Fourier--Bessel coefficients of actual L² vectors. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set PoincareBound MaassPoincare
open scoped ComplexConjugate

theorem logProbe_pairing_of_ae (c : ℝ → ℂ) (k : ℝ → ℝ) (ρ : ℂ)
    {a : ℝ} (ha : 0 < a) (u : ℝ)
    (hcoef : c =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y => (Real.sqrt y : ℂ) * ρ * (k (a * y) : ℂ)) :
    (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (sqrtProfile (scaledProbe u) a y * conj (c y))) =
      conj ρ * (realProbeAverage k u : ℂ) := by
  calc
    _ = ∫ y in Ioi (0 : ℝ), conj ρ * ((probeR (a * y / u) * k (a * y) / y : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [hcoef, ae_restrict_mem measurableSet_Ioi] with y hy hypos
      rw [hy]
      exact sqrtProfile_pairing_integrand k ρ a u hypos
    _ = conj ρ * (∫ y in Ioi (0 : ℝ), probeR (a * y / u) * k (a * y) / y : ℝ) := by
      rw [integral_const_mul, integral_complex_ofReal]
    _ = _ := by
      have hd : (∫ y in Ioi (0 : ℝ), probeR (a * y / u) * k (a * y) / y) = realProbeAverage k u :=
        logIntegral_dilate (fun s => probeR (s / u) * k s) ha
      rw [hd]

theorem surfaceL2_inner_scaledPoincare_of_fourier_ae {N : ℕ} (hN : 0 < N)
    (v : Lp ℂ 2 (quotientArea N)) (n : ℤ) (k : ℝ → ℝ) (ρ : ℂ)
    {u : ℝ} (hu : 0 < u) (hn : n ≠ 0)
    (hcoef : heightFourierCoefficient (surfaceL2Lift v) n =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y => (Real.sqrt y : ℂ) * ρ * (k ((n.natAbs : ℝ) * y) : ℂ)) :
    inner ℂ v
      (poincareL2 hN n (sqrtProfile_continuous (scaledProbe_continuous u) _)
        (div_pos hu (show (0 : ℝ) < n.natAbs by exact_mod_cast Int.natAbs_pos.mpr hn))
        (fun y hy => sqrtProfile_heightSupport
          (show (0 : ℝ) < n.natAbs by exact_mod_cast Int.natAbs_pos.mpr hn)
          (fun s hs => scaledProbe_support hu hs) hy)) =
      conj ρ * (realProbeAverage k u : ℂ) := by
  rw [surfaceL2_inner_poincare_eq_height]
  exact logProbe_pairing_of_ae _ k ρ (by exact_mod_cast Int.natAbs_pos.mpr hn) u hcoef

theorem surfaceL2_inner_scaledCombination_of_fourier_ae {N : ℕ} (hN : 0 < N)
    (v : Lp ℂ 2 (quotientArea N)) (I : Finset ℤ) (a : ℤ → ℂ)
    {P u : ℝ} (hP : 0 < P) (hu : 0 < u)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (k : ℝ → ℝ) (ρ : ℤ → ℂ)
    (hcoef : ∀ n ∈ I, heightFourierCoefficient (surfaceL2Lift v) n =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y => (Real.sqrt y : ℂ) * ρ n * (k ((n.natAbs : ℝ) * y) : ℂ)) :
    inner ℂ v
      (scaledCombinationL2 hN I a (scaledProbe u) (scaledProbe_continuous u) hu hP
        (fun s hs => scaledProbe_support hu hs) hn0 hnP) =
      (realProbeAverage k u : ℂ) * ∑ n ∈ I, a n * conj (ρ n) := by
  have hcont : ∀ n ∈ I, Continuous (scaledProfile (scaledProbe u) n) :=
    fun n _ => sqrtProfile_continuous (scaledProbe_continuous u) _
  have hheight := scaledProfile_heightSupport I hu hP (fun s hs => scaledProbe_support hu hs) hn0 hnP
  have heq := combinationL2_eq_sum hN I a (scaledProfile (scaledProbe u)) hcont
    (div_pos hu (mul_pos (by norm_num : (0 : ℝ) < 2) hP)) hheight
  change scaledCombinationL2 hN I a (scaledProbe u) (scaledProbe_continuous u) hu hP
    (fun s hs => scaledProbe_support hu hs) hn0 hnP = _ at heq
  rw [heq, inner_sum]
  simp_rw [inner_smul_right]
  calc
    _ = ∑ n : I, a n * (conj (ρ n) * (realProbeAverage k u : ℂ)) := by
      apply Finset.sum_congr rfl
      intro n _
      congr 1
      exact surfaceL2_inner_scaledPoincare_of_fourier_ae hN v n k (ρ n) hu
        (hn0 n n.property) (hcoef n n.property)
    _ = (realProbeAverage k u : ℂ) * ∑ n : I, a n * conj (ρ n) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ = _ := by rw [Finset.sum_coe_sort I (fun n => a n * conj (ρ n))]

end

end Erdos287.SpectralProbe
