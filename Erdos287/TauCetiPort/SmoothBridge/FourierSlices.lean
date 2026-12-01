module

public import Erdos287.MaassPoincare.LiftFourierL2
public import Erdos287.SpectralGap.MeasurableCuspFourier

@[expose] public section

namespace Erdos287.TauCetiPort.SmoothBridge

open MeasureTheory Set MaassPoincare SpectralGap
open scoped ENNReal

noncomputable section

/-- The actual Fourier coefficients determine an `L²` function on a width-one interval. -/
theorem ae_eq_of_fourierCoeffOn_eq {f g : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ico (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Ico (0 : ℝ) 1)))
    (he : ∀ n : ℤ, fourierCoeffOn (by norm_num : (0 : ℝ) < 1) f n =
      fourierCoeffOn (by norm_num : (0 : ℝ) < 1) g n) :
    f =ᵐ[volume.restrict (Ico (0 : ℝ) 1)] g := by
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  rw [restrict_Ico_eq_restrict_Ioc] at hf hg ⊢
  have hf' : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) (0 + 1))) := by simpa using hf
  have hg' : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) (0 + 1))) := by simpa using hg
  let F := hf'.memLp_liftIoc.haarAddCircle
  let G := hg'.memLp_liftIoc.haarAddCircle
  have hLp : F.toLp _ = G.toLp _ := by
    apply (fourierBasis (T := (1 : ℝ))).repr.injective
    ext n
    simp only [fourierBasis_repr]
    rw [congrFun (fourierCoeff_congr_ae F.coeFn_toLp) n,
      congrFun (fourierCoeff_congr_ae G.coeFn_toLp) n,
      fourierCoeff_liftIoc_eq, fourierCoeff_liftIoc_eq]
    simpa only [zero_add] using he n
  have hcircle := (F.toLp_eq_toLp_iff G).mp hLp
  have hvol : AddCircle.liftIoc 1 0 f =ᵐ[volume] AddCircle.liftIoc 1 0 g := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simpa using hcircle
  have hreal := (UnitAddCircle.measurePreserving_mk 0).quasiMeasurePreserving.ae hvol
  simp only [zero_add] at hreal
  filter_upwards [hreal, ae_restrict_mem measurableSet_Ioc] with x hx hxm
  have hxm' : x ∈ Ioc (0 : ℝ) (0 + 1) := by simpa using hxm
  simpa only [AddCircle.liftIoc_coe_apply hxm'] using hx

/-- A continuous upper-half-plane function has square-integrable compact horocycle slices. -/
theorem continuous_horocycle_memLp {F : UpperHalfPlane → ℂ} (hF : Continuous F)
    {y : ℝ} (hy : 0 < y) :
    MemLp (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩))
      2 (volume.restrict (Ico (0 : ℝ) 1)) := by
  have hc : Continuous (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩)) := by
    apply hF.comp
    have he : (fun x : ℝ => UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) =
        fun x : ℝ => (⟨(⟨x, y⟩ : ℂ), hy⟩ : UpperHalfPlane) := by
      funext x
      exact UpperHalfPlane.ofComplex_apply_of_im_pos hy
    rw [he]
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : ℝ => (⟨x, y⟩ : ℂ))
    have he' : (fun x : ℝ => (⟨x, y⟩ : ℂ)) =
        fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I := by
      funext x
      exact Complex.ext (by simp) (by simp)
    rw [he']
    exact Complex.continuous_ofReal.add continuous_const
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  exact (hc.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self

/-- The genuine quotient lift has `L²` horocycle slices at almost every positive height. -/
theorem surfaceL2Lift_horocycle_memLp_ae {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) :
    ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      MemLp (fun x : ℝ => surfaceL2Lift u (UpperHalfPlane.ofComplex ⟨x, y⟩))
        2 (volume.restrict (Ico (0 : ℝ) 1)) := by
  have hcover : Ioi (0 : ℝ) = ⋃ n : ℕ, Ici (1 / (n + 1 : ℝ)) := by
    ext y
    simp only [mem_Ioi, mem_iUnion, mem_Ici]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hy
      exact ⟨n, hn.le⟩
    · rintro ⟨n, hn⟩
      exact (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)).trans_le hn
  rw [hcover, ae_restrict_iUnion_iff]
  intro n
  exact measurable_cusp_horocycle_memLp_ae (surfaceL2Lift_measurable u)
    (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))
    (surfaceL2Lift_integrable_sq_highStrip hN u (by positivity))

end

end Erdos287.TauCetiPort.SmoothBridge
