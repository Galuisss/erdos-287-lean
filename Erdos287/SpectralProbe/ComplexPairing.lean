module

public import Erdos287.SpectralProbe.LpPairing

/-! Genuine height pairings with arbitrary complex logarithmic probes. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set PoincareBound MaassPoincare
open scoped ComplexConjugate

def complexProbeAverage (g : ℝ → ℂ) (k : ℝ → ℝ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), (1 / s : ℝ) • (g s * (k s : ℂ))

lemma complex_logIntegral_dilate (F : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ y in Ioi (0 : ℝ), (1 / y : ℝ) • F (a * y)) =
      ∫ y in Ioi (0 : ℝ), (1 / y : ℝ) • F y := by
  have hpoint {y : ℝ} (hy : 0 < y) :
      (1 / y : ℝ) • F (a * y) = a • ((1 / (a * y) : ℝ) • F (a * y)) := by
    rw [smul_smul]
    congr 1
    field_simp
  calc
    _ = ∫ y in Ioi (0 : ℝ), a • ((1 / (a * y) : ℝ) • F (a * y)) :=
      setIntegral_congr_fun measurableSet_Ioi (fun y hy => hpoint hy)
    _ = a • ∫ y in Ioi (0 : ℝ), (1 / (a * y) : ℝ) • F (a * y) := integral_smul _ _
    _ = a • (a⁻¹ • ∫ y in Ioi (0 : ℝ), (1 / y : ℝ) • F y) := by
      rw [integral_comp_mul_left_Ioi (fun y => (1 / y : ℝ) • F y) 0 ha]
      simp only [mul_zero]
    _ = _ := by rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

lemma complex_sqrtProfile_pairing_integrand (g : ℝ → ℂ) (k : ℝ → ℝ) (ρ : ℂ) (a : ℝ)
    {y : ℝ} (hy : 0 < y) :
    (1 / y ^ 2 : ℝ) •
        (sqrtProfile g a y * conj ((Real.sqrt y : ℂ) * ρ * (k (a * y) : ℂ))) =
      conj ρ * ((1 / y : ℝ) • (g (a * y) * (k (a * y) : ℂ))) := by
  have hreal : Real.sqrt y ^ 2 / y ^ 2 = 1 / y := by rw [Real.sq_sqrt hy.le]; field_simp
  calc
    _ = conj ρ * ((Real.sqrt y ^ 2 / y ^ 2 : ℝ) : ℂ) * (g (a * y) * (k (a * y) : ℂ)) := by
      simp only [sqrtProfile, map_mul, Complex.conj_ofReal, Algebra.smul_def]
      push_cast
      ring_nf <;> ac_rfl
    _ = _ := by rw [hreal]; simp only [Complex.real_smul]; ring

theorem complex_logProbe_pairing_of_ae (c : ℝ → ℂ) (g : ℝ → ℂ) (k : ℝ → ℝ) (ρ : ℂ)
    {a : ℝ} (ha : 0 < a)
    (hcoef : c =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y => (Real.sqrt y : ℂ) * ρ * (k (a * y) : ℂ)) :
    (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (sqrtProfile g a y * conj (c y))) =
      conj ρ * complexProbeAverage g k := by
  calc
    _ = ∫ y in Ioi (0 : ℝ), conj ρ * ((1 / y : ℝ) • (g (a * y) * (k (a * y) : ℂ))) := by
      apply integral_congr_ae
      filter_upwards [hcoef, ae_restrict_mem measurableSet_Ioi] with y hy hypos
      rw [hy]
      exact complex_sqrtProfile_pairing_integrand g k ρ a hypos
    _ = conj ρ * (∫ y in Ioi (0 : ℝ), (1 / y : ℝ) • (g (a * y) * (k (a * y) : ℂ))) :=
      integral_const_mul _ _
    _ = _ := by rw [complex_logIntegral_dilate (fun s => g s * (k s : ℂ)) ha]; rfl

theorem surfaceL2_inner_complexScaledPoincare_of_fourier_ae {N : ℕ} (hN : 0 < N)
    (v : Lp ℂ 2 (quotientArea N)) (n : ℤ) (g : ℝ → ℂ) (hg : Continuous g)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    (k : ℝ → ℝ) (ρ : ℂ) (hn : n ≠ 0)
    (hcoef : heightFourierCoefficient (surfaceL2Lift v) n =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y => (Real.sqrt y : ℂ) * ρ * (k ((n.natAbs : ℝ) * y) : ℂ)) :
    inner ℂ v
      (poincareL2 hN n (sqrtProfile_continuous hg _)
        (div_pos hl (show (0 : ℝ) < n.natAbs by exact_mod_cast Int.natAbs_pos.mpr hn))
        (fun y hy => sqrtProfile_heightSupport
          (show (0 : ℝ) < n.natAbs by exact_mod_cast Int.natAbs_pos.mpr hn) hcut hy)) =
      conj ρ * complexProbeAverage g k := by
  rw [surfaceL2_inner_poincare_eq_height]
  exact complex_logProbe_pairing_of_ae _ g k ρ (by exact_mod_cast Int.natAbs_pos.mpr hn) hcoef

end

end Erdos287.SpectralProbe
