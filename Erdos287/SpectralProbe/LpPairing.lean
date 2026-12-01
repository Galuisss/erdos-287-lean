module

public import Erdos287.SpectralProbe.LpUnfolding
public import Erdos287.SpectralProbe.ProfilePairing

/-! Genuine Fourier-height pairings for arbitrary quotient L² vectors. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare PoincareBound
open scoped ComplexConjugate

theorem surfaceL2_inner_poincare_eq_height {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    inner ℂ u (poincareL2 hN n hφ hb hcut) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (surfaceL2Lift u) n y)) := by
  have hstrip := integrable_seed_times_surfaceL2Lift hN u n hφ hb hcut
  rw [L2.inner_def]
  calc
    _ = ∫ q : CongruenceSurface N, seriesOnSurface N n φ q * conj (surfaceL2MeasurableRep u q)
        ∂quotientArea N := by
      apply integral_congr_ae
      filter_upwards [surfaceL2MeasurableRep_ae u,
        (memLp_seriesOnSurface hN n hφ hb hcut).coeFn_toLp] with q hq hP
      change (poincareL2 hN n hφ hb hcut) q = seriesOnSurface N n φ q at hP
      rw [RCLike.inner_apply, hq, hP]
    _ = ∫ z in congruenceDomain N, series N n φ z * conj (surfaceL2Lift u z) := by
      have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
      have hm : Measurable (fun q => seriesOnSurface N n φ q * conj (surfaceL2MeasurableRep u q)) :=
        (measurable_seriesOnSurface hN n hφ hb (fun y hy => (hcut y hy).1)).mul
          (Complex.continuous_conj.measurable.comp (surfaceL2MeasurableRep_measurable u))
      rw [quotientArea, integral_map hπ.aemeasurable hm.aestronglyMeasurable]
      rfl
    _ = ∫ z in standardStrip, seed n φ z * conj (surfaceL2Lift u z) :=
      (integrable_and_unfold_of_strip hN n hφ hb (fun y hy => (hcut y hy).1)
        (Complex.continuous_conj.measurable.comp (surfaceL2Lift_measurable u))
        (fun g z => congrArg conj (invariant_gamma_of_effective (surfaceL2Lift_invariant u) g z)) hstrip).2
    _ = _ := by
      rw [integral_standardStrip_eq_iterated hstrip]
      exact setIntegral_congr_fun measurableSet_Ioi
        (fun y hy => integral_seed_pairing_horizontal n φ (surfaceL2Lift u) hy)

theorem integrable_surfaceL2_height_pairing {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (fun y => (1 / y ^ 2 : ℝ) •
      (φ y * conj (heightFourierCoefficient (surfaceL2Lift u) n y))) (Ioi (0 : ℝ)) := by
  have hi := integrable_seed_times_surfaceL2Lift hN u n hφ hb hcut
  have hh : IntegrableOn (fun y => ∫ x in Ico (0 : ℝ) 1,
      coordinateAreaIntegrand (fun z => seed n φ z * conj (surfaceL2Lift u z)) (x, y)) (Ioi (0 : ℝ)) :=
    (integrable_coordinateAreaIntegrand hi).integral_prod_right
  exact IntegrableOn.congr_fun hh
    (fun y hy => integral_seed_pairing_horizontal n φ (surfaceL2Lift u) hy) measurableSet_Ioi

end

end Erdos287.SpectralProbe
