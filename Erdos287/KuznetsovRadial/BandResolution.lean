module

public import Erdos287.SpectralProbe.CalculusNorm
public import Erdos287.KuznetsovRadial.BandSupport

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos287.KuznetsovRadial

open MaassPoincare SpectralResolution

lemma surfaceBorelCalculus_indicator {N : ℕ} (hN : 0 < N) (B : Set ℝ) (hB : MeasurableSet B) :
    surfaceBorelCalculus hN (.indicator B hB) = surfaceSpectralProjection hN B hB := rfl

lemma surface_projection_add_compl {N : ℕ} (hN : 0 < N) (B : Set ℝ) (hB : MeasurableSet B) :
    surfaceSpectralProjection hN B hB + surfaceSpectralProjection hN Bᶜ hB.compl = 1 := by
  let R := surfaceResolvent hN
  let s : Set (spectrum ℝ R) := fun t => operatorParameter t ∈ B
  have hs : MeasurableSet s := hB.preimage (operatorParameter_measurable.comp measurable_subtype_coe)
  have hh := spectralProjection_disjoint_union R (surfaceResolvent_isSelfAdjoint hN) s sᶜ hs hs.compl
    disjoint_compl_right
  have hU : spectralProjection R (surfaceResolvent_isSelfAdjoint hN) (s ∪ sᶜ) (hs.union hs.compl) = 1 := by
    have harg : (⟨s ∪ sᶜ, hs.union hs.compl⟩ : {t : Set (spectrum ℝ R) // MeasurableSet t}) =
        ⟨univ, MeasurableSet.univ⟩ := Subtype.ext (Set.union_compl_self s)
    have he := congrArg (fun q : {t : Set (spectrum ℝ R) // MeasurableSet t} =>
      spectralProjection R (surfaceResolvent_isSelfAdjoint hN) q.val q.prop) harg
    exact he.trans (spectralProjection_univ R (surfaceResolvent_isSelfAdjoint hN))
  exact hh.symm.trans hU

lemma surface_projection_compl_apply {N : ℕ} (hN : 0 < N) (B : Set ℝ) (hB : MeasurableSet B)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN Bᶜ hB.compl u = u - surfaceSpectralProjection hN B hB u := by
  have hh := congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S u)
    (surface_projection_add_compl hN B hB)
  simp only [add_apply, one_apply_eq_self] at hh
  exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hh)

/-- The genuine surface scalar spectral measure is almost everywhere nonnegative. -/
lemma surfaceSpectralMeasure_ae_nonnegative {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) : ∀ᵐ r ∂surfaceSpectralMeasure hN u, 0 ≤ r := by
  have he : {r : ℝ | ¬0 ≤ r} = Iio (0 : ℝ) := by ext r; simp
  rw [ae_iff, he]
  exact surfaceSpectralMeasure_nonnegative_support hN u

/-- Genuine finite nonnegative surface spectral bands exhaust every actual quotient `L²` vector
in Hilbert norm. -/
theorem surface_band_tendsto {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) :
    Tendsto (fun j : ℕ => surfaceSpectralProjection hN (Icc 0 (j : ℝ)) measurableSet_Icc u)
      atTop (𝓝 u) := by
  let f (j : ℕ) : BoundedBorelFunction ℝ :=
    .indicator (Icc 0 (j : ℝ))ᶜ measurableSet_Icc.compl
  have hf (j : ℕ) : AEStronglyMeasurable (f j) (surfaceSpectralMeasure hN u) :=
    (f j).measurable.aestronglyMeasurable
  have hbound (j : ℕ) : ∀ᵐ r ∂surfaceSpectralMeasure hN u, ‖f j r‖ ≤ (1 : ℝ) :=
    Eventually.of_forall (f j).norm_le
  have hlim : ∀ᵐ r ∂surfaceSpectralMeasure hN u,
      Tendsto (fun j : ℕ => f j r) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [surfaceSpectralMeasure_ae_nonnegative hN u] with r hr
    have he : (fun j : ℕ => f j r) =ᶠ[atTop] (fun _ => 0) := by
      filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop)
        (eventually_ge_atTop r)] with j hj
      have hmem : r ∈ Icc 0 (j : ℝ) := ⟨hr, hj⟩
      simp only [f, BoundedBorelFunction.indicator, Set.indicator_of_notMem (show r ∉ (Icc 0 (j : ℝ))ᶜ from fun h => h hmem)]
    exact tendsto_const_nhds.congr' he.symm
  have hi := tendsto_integral_of_dominated_convergence (μ := surfaceSpectralMeasure hN u)
    (fun _ : ℝ => (1 : ℝ)) hf (integrable_const 1) hbound hlim
  simp only [integral_zero] at hi
  have hnorm (j : ℕ) :
      ‖u - surfaceSpectralProjection hN (Icc 0 (j : ℝ)) measurableSet_Icc u‖ ^ 2 =
        ∫ r, f j r ∂surfaceSpectralMeasure hN u := by
    rw [← surface_projection_compl_apply hN (Icc 0 (j : ℝ)) measurableSet_Icc u,
      ← surfaceBorelCalculus_indicator, SpectralProbe.surfaceBorelCalculus_norm_sq]
    apply integral_congr_ae
    filter_upwards [] with r
    by_cases hr : r ∈ (Icc 0 (j : ℝ))ᶜ <;>
      simp only [f, BoundedBorelFunction.indicator, Set.indicator, hr, ↓reduceIte, one_pow, zero_pow (by norm_num : 2 ≠ 0)]
  have hsquare : Tendsto
      (fun j : ℕ => ‖u - surfaceSpectralProjection hN (Icc 0 (j : ℝ)) measurableSet_Icc u‖ ^ 2)
      atTop (𝓝 0) := by simpa only [hnorm] using hi
  have hnorm0 := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsquare
  change Tendsto
    (fun j : ℕ => Real.sqrt (‖u - surfaceSpectralProjection hN (Icc 0 (j : ℝ)) measurableSet_Icc u‖ ^ 2))
    atTop (𝓝 (Real.sqrt 0)) at hnorm0
  simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] at hnorm0
  have hd : Tendsto (fun j : ℕ => u - surfaceSpectralProjection hN (Icc 0 (j : ℝ)) measurableSet_Icc u)
      atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
  have hh : Tendsto (fun j : ℕ => u - (u - surfaceSpectralProjection hN (Icc 0 (j : ℝ)) measurableSet_Icc u))
      atTop (𝓝 (u - 0)) := tendsto_const_nhds.sub hd
  simpa only [sub_sub_cancel, sub_zero] using hh

end Erdos287.KuznetsovRadial
