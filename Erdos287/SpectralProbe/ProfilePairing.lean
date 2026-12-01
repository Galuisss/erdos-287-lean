module

public import Erdos287.SpectralProbe.Pairing

/-! Exact logarithmic probe pairings from the genuine horocycle Fourier coefficients. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set PoincareBound MaassPoincare
open scoped ComplexConjugate

def realProbeAverage (k : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), probeR (s / u) * k s / s

lemma sqrtProfile_pairing_integrand (k : ℝ → ℝ) (ρ : ℂ) (a u : ℝ)
    {y : ℝ} (hy : 0 < y) :
    (1 / y ^ 2 : ℝ) •
        (sqrtProfile (scaledProbe u) a y * conj ((Real.sqrt y : ℂ) * ρ * (k (a * y) : ℂ))) =
      conj ρ * ((probeR (a * y / u) * k (a * y) / y : ℝ) : ℂ) := by
  have hreal : (1 / y ^ 2) * Real.sqrt y * Real.sqrt y * probeR (a * y / u) * k (a * y) =
      probeR (a * y / u) * k (a * y) / y := by
    calc
      _ = Real.sqrt y ^ 2 * probeR (a * y / u) * k (a * y) / y ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hy.le]; field_simp
  calc
    _ = conj ρ * (((1 / y ^ 2) * Real.sqrt y * Real.sqrt y * probeR (a * y / u) * k (a * y) : ℝ) : ℂ) := by
      simp only [sqrtProfile, scaledProbe, probe, map_mul, Complex.conj_ofReal, Algebra.smul_def]
      push_cast
      ring_nf <;> ac_rfl
    _ = _ := by rw [hreal]

theorem heightPairing_sqrtProfile_of_fourier (F : UpperHalfPlane → ℂ) (n : ℤ)
    (k : ℝ → ℝ) (ρ : ℂ) {a : ℝ} (ha : 0 < a) (u : ℝ)
    (hcoef : ∀ y, 0 < y → heightFourierCoefficient F n y =
      (Real.sqrt y : ℂ) * ρ * (k (a * y) : ℂ)) :
    (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
      (sqrtProfile (scaledProbe u) a y * conj (heightFourierCoefficient F n y))) =
      conj ρ * (realProbeAverage k u : ℂ) := by
  calc
    _ = ∫ y in Ioi (0 : ℝ), conj ρ * ((probeR (a * y / u) * k (a * y) / y : ℝ) : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      dsimp only
      rw [hcoef y hy]
      exact sqrtProfile_pairing_integrand k ρ a u hy
    _ = conj ρ * (∫ y in Ioi (0 : ℝ), probeR (a * y / u) * k (a * y) / y : ℝ) := by
      rw [integral_const_mul, integral_complex_ofReal]
    _ = _ := by
      have hd : (∫ y in Ioi (0 : ℝ), probeR (a * y / u) * k (a * y) / y) = realProbeAverage k u :=
        logIntegral_dilate (fun s => probeR (s / u) * k s) ha
      rw [hd]

theorem continuousSurfaceVector_inner_scaledPoincare_of_fourier {N : ℕ} (hN : 0 < N)
    {F : UpperHalfPlane → ℂ} (hFc : Continuous F)
    (hFi : ∀ (g : effectiveGamma0 N) z, F (g • z) = F z)
    (hFl : MemLp F 2 (volume.restrict (congruenceDomain N))) (n : ℤ)
    (k : ℝ → ℝ) (ρ : ℂ) {u : ℝ} (hu : 0 < u) (hn : n ≠ 0)
    (hcoef : ∀ y, 0 < y → heightFourierCoefficient F n y =
      (Real.sqrt y : ℂ) * ρ * (k ((n.natAbs : ℝ) * y) : ℂ)) :
    inner ℂ (continuousSurfaceVector hFc hFi hFl)
      (poincareL2 hN n (sqrtProfile_continuous (scaledProbe_continuous u) _)
        (div_pos hu (show (0 : ℝ) < n.natAbs by exact_mod_cast Int.natAbs_pos.mpr hn))
        (fun y hy => sqrtProfile_heightSupport
          (show (0 : ℝ) < n.natAbs by exact_mod_cast Int.natAbs_pos.mpr hn)
          (fun s hs => scaledProbe_support hu hs) hy)) =
      conj ρ * (realProbeAverage k u : ℂ) := by
  rw [continuousSurfaceVector_inner_poincare hN hFc hFi hFl]
  exact heightPairing_sqrtProfile_of_fourier F n k ρ
    (by exact_mod_cast Int.natAbs_pos.mpr hn) u hcoef

theorem continuousSurfaceVector_inner_scaledCombination_of_fourier {N : ℕ} (hN : 0 < N)
    {F : UpperHalfPlane → ℂ} (hFc : Continuous F)
    (hFi : ∀ (g : effectiveGamma0 N) z, F (g • z) = F z)
    (hFl : MemLp F 2 (volume.restrict (congruenceDomain N)))
    (I : Finset ℤ) (a : ℤ → ℂ) {P u : ℝ} (hP : 0 < P) (hu : 0 < u)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (k : ℝ → ℝ) (ρ : ℤ → ℂ)
    (hcoef : ∀ n ∈ I, ∀ y, 0 < y → heightFourierCoefficient F n y =
      (Real.sqrt y : ℂ) * ρ n * (k ((n.natAbs : ℝ) * y) : ℂ)) :
    inner ℂ (continuousSurfaceVector hFc hFi hFl)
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
      exact continuousSurfaceVector_inner_scaledPoincare_of_fourier hN hFc hFi hFl n k (ρ n) hu
        (hn0 n n.property) (hcoef n n.property)
    _ = (realProbeAverage k u : ℂ) * ∑ n : I, a n * conj (ρ n) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ = _ := by rw [Finset.sum_coe_sort I (fun n => a n * conj (ρ n))]

end

end Erdos287.SpectralProbe
