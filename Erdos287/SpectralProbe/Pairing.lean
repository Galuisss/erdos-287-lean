module

public import Erdos287.SpectralProbe.Dilation
public import Erdos287.MaassPoincare.SmoothDomain

/-! Exact Fourier-height pairings for actual continuous automorphic surface vectors. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare PoincareBound
open scoped ComplexConjugate

def continuousSurfaceFunction {N : ℕ} (F : UpperHalfPlane → ℂ)
    (hFi : ∀ (g : effectiveGamma0 N) z, F (g • z) = F z) : CongruenceSurface N → ℂ :=
  Quotient.lift F (fun x y hxy => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hxy
    rw [← hg]
    exact hFi g y)

lemma continuousSurfaceFunction_memLp {N : ℕ} {F : UpperHalfPlane → ℂ} (hFc : Continuous F)
    (hFi : ∀ (g : effectiveGamma0 N) z, F (g • z) = F z)
    (hFl : MemLp F 2 (volume.restrict (congruenceDomain N))) :
    MemLp (continuousSurfaceFunction F hFi) 2 (quotientArea N) := by
  have hm : Measurable (continuousSurfaceFunction F hFi) := measurable_from_quotient.mpr hFc.measurable
  exact (memLp_map_measure_iff hm.aestronglyMeasurable measurable_quotient_mk''.aemeasurable).mpr hFl

def continuousSurfaceVector {N : ℕ} {F : UpperHalfPlane → ℂ} (hFc : Continuous F)
    (hFi : ∀ (g : effectiveGamma0 N) z, F (g • z) = F z)
    (hFl : MemLp F 2 (volume.restrict (congruenceDomain N))) : Lp ℂ 2 (quotientArea N) :=
  (continuousSurfaceFunction_memLp hFc hFi hFl).toLp (continuousSurfaceFunction F hFi)

theorem continuousSurfaceVector_inner_poincare {N : ℕ} (hN : 0 < N)
    {F : UpperHalfPlane → ℂ} (hFc : Continuous F)
    (hFi : ∀ (g : effectiveGamma0 N) z, F (g • z) = F z)
    (hFl : MemLp F 2 (volume.restrict (congruenceDomain N))) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    inner ℂ (continuousSurfaceVector hFc hFi hFl) (poincareL2 hN n hφ hb hcut) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (φ y * conj (heightFourierCoefficient F n y)) := by
  rw [L2.inner_def]
  calc
    _ = ∫ u : CongruenceSurface N, seriesOnSurface N n φ u * conj (continuousSurfaceFunction F hFi u)
        ∂quotientArea N := by
      apply integral_congr_ae
      filter_upwards [(continuousSurfaceFunction_memLp hFc hFi hFl).coeFn_toLp,
        (memLp_seriesOnSurface hN n hφ hb hcut).coeFn_toLp] with u hu hv
      change (continuousSurfaceVector hFc hFi hFl) u = continuousSurfaceFunction F hFi u at hu
      change (poincareL2 hN n hφ hb hcut) u = seriesOnSurface N n φ u at hv
      rw [RCLike.inner_apply, hu, hv]
    _ = ∫ z in congruenceDomain N, series N n φ z * conj (F z) := by
      have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
      have hP := measurable_seriesOnSurface hN n hφ hb (fun y hy => (hcut y hy).1)
      have hF : Measurable (continuousSurfaceFunction F hFi) := measurable_from_quotient.mpr hFc.measurable
      have hm : Measurable (fun u => seriesOnSurface N n φ u * conj (continuousSurfaceFunction F hFi u)) :=
        hP.mul (Complex.continuous_conj.measurable.comp hF)
      rw [quotientArea, integral_map hπ.aemeasurable hm.aestronglyMeasurable]
      rfl
    _ = ∫ z in standardStrip, seed n φ z * conj (F z) :=
      (integrable_and_unfold_series_mul hN n hφ hb hcut (Complex.continuous_conj.comp hFc)
        (fun g z => congrArg conj (invariant_gamma_of_effective hFi g z))).2
    _ = _ := integral_seed_pairing_eq_height n hφ hb hcut hFc

theorem combinationL2_eq_sum {N : ℕ} (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ)
    (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, Continuous (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    combinationL2 hN I a φ hφ hb hcut =
      ∑ n : I, a n • poincareL2 hN n (hφ n n.property) hb (hcut n n.property) := by
  apply Lp.ext
  have hparts : ∀ᵐ u ∂quotientArea N, ∀ n : I,
      (poincareL2 hN n (hφ n n.property) hb (hcut n n.property)) u = seriesOnSurface N n (φ n) u :=
    ae_all_iff.mpr (fun n => (memLp_seriesOnSurface hN n (hφ n n.property) hb (hcut n n.property)).coeFn_toLp)
  have hsmul : ∀ᵐ u ∂quotientArea N, ∀ n : I,
      (a n • poincareL2 hN n (hφ n n.property) hb (hcut n n.property)) u =
        a n • (poincareL2 hN n (hφ n n.property) hb (hcut n n.property)) u :=
    ae_all_iff.mpr (fun n => Lp.coeFn_smul _ _)
  filter_upwards [(memLp_surfaceCombination hN I a φ hφ hb hcut).coeFn_toLp,
    Lp.coeFn_fun_finsetSum Finset.univ (fun n : I => a n • poincareL2 hN n (hφ n n.property) hb (hcut n n.property)),
    hparts, hsmul] with u hu hv hp hs
  change (combinationL2 hN I a φ hφ hb hcut) u = surfaceCombination N I a φ u at hu
  rw [hu, hv]
  simp_rw [hs, hp, smul_eq_mul]
  exact (Finset.sum_attach I (fun n => a n * seriesOnSurface N n (φ n) u)).symm

end

end Erdos287.SpectralProbe
