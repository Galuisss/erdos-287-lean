module

public import Erdos287.SpectralGap.CuspMeanTail
public import Erdos287.SpectralGap.SmoothCuspKernel

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem periodic_cusp_tail_le_dist_add_energy {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b : ℝ} (hb : 0 < b) (hLp : MemLp F 2 (volume.restrict (highStrip b)))
    (hEnergy : IntegrableOn (PeriodizationEnergy.energy F) (highStrip b))
    {u : Lp ℂ 2 (volume.restrict (highStrip b))} (hu : u ∈ stripCuspSpace b) :
    (∫ z in highStrip b, ‖F z‖ ^ 2) ≤ ‖hLp.toLp F - u‖ ^ 2 +
      (1 / b ^ 2) * ∫ z in highStrip b, PeriodizationEnergy.energy F z := by
  have hMass : IntegrableOn (fun z => ‖F z‖ ^ 2) (highStrip b) :=
    (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp
  let hp := stripMean_memLp hF hper hb hMass
  have he : ‖hp.toLp (stripMean F)‖ ^ 2 = ∫ z in highStrip b, ‖stripMean F z‖ ^ 2 := by
    rw [PoincareBound.l2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp] with z hz
    rw [hz]
  have hn := stripMean_norm_le_dist_cusp hF hper hb hLp hu
  change ‖hp.toLp (stripMean F)‖ ≤ ‖hLp.toLp F - u‖ at hn
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [he] at hs
  exact (periodic_cusp_tail_le_mean_add_energy hF hper hb hMass hEnergy).trans
    (add_le_add hs le_rfl)

/-- Ordinary smooth form approximants have uniformly small genuine cusp tails near a true
all-cusp vector, without any zero-mode constraint on those approximants. -/
theorem normalized_cusp_tail_le_defect_add_energy {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    {u : Lp ℂ 2 (quotientArea N)} (hu : u ∈ allCuspSurfaceSpace hN)
    (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b) :
    (∫ z in highStrip b, ‖modularCuspChart hN F g z‖ ^ 2) ≤
      ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * b))) * ‖smoothL2Embedding N F - u‖ ^ 2 +
        (1 / b ^ 2) * ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * b))) *
          ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  have hzero := (mem_allCuspSurfaceSpace_iff hN u).mp hu g ⟨b, hb⟩
  have he := normalized_cusp_energy_bound hN F hE g hb
  have ht := periodic_cusp_tail_le_dist_add_energy (modularCuspChart_coordinateSmooth hN F g)
    (modularCuspChart_periodic hN F g) hb (smoothCusp_memLp hN F g hb) he.1 hzero
  rw [← cuspLpPullback_smooth hN F g hb, ← map_sub] at ht
  have hd := cuspLpValue_norm_sq_le hN g hb (smoothL2Embedding N F - u)
  change ‖cuspLpPullback hN g hb (smoothL2Embedding N F - u)‖ ^ 2 ≤ _ at hd
  apply ht.trans
  have henergy := mul_le_mul_of_nonneg_left he.2 (one_div_nonneg.mpr (sq_nonneg b))
  simpa only [mul_assoc] using add_le_add hd henergy

end

end Erdos287.SpectralGap
