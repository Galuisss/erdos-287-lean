module

public import Erdos287.MaassPoincare.SmallBandCompactness.Band
public import Erdos287.MaassPoincare.SmallBandCompactness.FormHardy
public import Erdos287.MaassPoincare.SmallBandCompactness.LocalRellich
public import Erdos287.MaassPoincare.SmallBandCompactness.CompactControl

@[expose] public section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set SpectralGap

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The full original spectral subspace below any `T < 1/4` is finite-dimensional. -/
theorem finiteDimensional_surfaceBandSpace {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT0 : 0 ≤ T) (hT : T < 1 / 4) : FiniteDimensional ℂ (surfaceBandSpace hN T) := by
  let S := surfaceBandSpace hN T
  letI : CompleteSpace S := (surfaceBandSpace_isClosed hN T).completeSpace_coe
  let K := congruenceCore N (4 : ℝ)
  let L : S →L[ℂ] SurfaceFormDomain hN := (surfaceBandFormLift hN T).domRestrict S
  let R := (surfaceFormCoreRestriction hN K (isCompact_congruenceCore hN 4).measurableSet).comp L
  have hR : IsCompactOperator R :=
    (surfaceFormCoreRestriction_isCompactOperator hN (isCompact_congruenceCore hN 4)).comp_clm L
  have hδ : 0 < 1 - 4 * T := by linarith
  let A := Real.sqrt (6 / (1 - 4 * T))
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hAsq : A ^ 2 = 6 / (1 - 4 * T) := Real.sq_sqrt (by positivity)
  apply finiteDimensional_of_compact_control R hR hA
  intro x
  have hfix := (mem_surfaceBandSpace_iff hN T x.val).mp x.property
  have hh := surfaceForm_hardy hN (surfaceBandFormLift hN T x.val)
  rw [surfaceBandFormLift_value, hfix] at hh
  have hcoercive : ‖x.val‖ ^ 2 ≤
      4 * (‖surfaceBandFormLift hN T x.val‖ ^ 2 - ‖x.val‖ ^ 2) + 6 * ‖R x‖ ^ 2 := hh
  have habsorb := surfaceBandFormLift_absorb hN hT0 x hcoercive
  have hsq : ‖x‖ ^ 2 ≤ (A * ‖R x‖) ^ 2 := by
    calc
      _ ≤ (6 * ‖R x‖ ^ 2) / (1 - 4 * T) := (le_div_iff₀ hδ).mpr (by
        simpa only [Submodule.norm_coe, mul_comm] using habsorb)
      _ = _ := by rw [mul_pow, hAsq]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))).mp hsq

lemma surfaceSpectralProjection_range_eq_bandSpace {N : ℕ} (hN : 0 < N) (T : ℝ) :
    LinearMap.range (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc).toLinearMap =
      surfaceBandSpace hN T := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact surfaceSpectralProjection_mem_bandSpace hN T y
  · intro hx
    exact ⟨x, (mem_surfaceBandSpace_iff hN T x).mp hx⟩

/-- The image of the genuine original surface PVM on `[0,T]`, including residual spectrum,
is finite-dimensional for every `0 ≤ T < 1/4`. -/
theorem finiteDimensional_surfaceSpectralProjection_range {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT0 : 0 ≤ T) (hT : T < 1 / 4) :
    FiniteDimensional ℂ (LinearMap.range
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc).toLinearMap) := by
  rw [surfaceSpectralProjection_range_eq_bandSpace]
  exact finiteDimensional_surfaceBandSpace hN hT0 hT

end

end Erdos287.MaassPoincare.SmallBandCompactness
