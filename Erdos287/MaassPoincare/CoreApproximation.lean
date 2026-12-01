module

public import Erdos287.MaassPoincare.CoreCombinations
public import Erdos287.MaassPoincare.InteriorSmoothL2
public import Erdos287.MaassPoincare.PeriodizationDifference
public import Erdos287.MaassPoincare.StripFourierDensity

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ENNReal ComplexConjugate

lemma norm_smooth_sub_combination_sq {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, Continuous (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ‖smoothL2Embedding N F - PoincareBound.combinationL2 hN I a φ hφ hb hcut‖ ^ 2 =
      ∫ z in congruenceDomain N, ‖F.val z - PoincareBound.seriesCombination N I a φ z‖ ^ 2 := by
  rw [PoincareBound.l2_norm_sq_eq_integral (quotientArea N)]
  have he : (∫ u : CongruenceSurface N,
      ‖(smoothL2Embedding N F - PoincareBound.combinationL2 hN I a φ hφ hb hcut) u‖ ^ 2 ∂quotientArea N) =
      ∫ u : CongruenceSurface N, ‖smoothSurfaceFunction F u - PoincareBound.surfaceCombination N I a φ u‖ ^ 2
        ∂quotientArea N := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (smoothL2Embedding N F) (PoincareBound.combinationL2 hN I a φ hφ hb hcut),
      (smoothSurfaceFunction_memLp F).coeFn_toLp,
      (PoincareBound.memLp_surfaceCombination hN I a φ hφ hb hcut).coeFn_toLp] with u hu hF hC
    change (smoothL2Embedding N F) u = smoothSurfaceFunction F u at hF
    change (PoincareBound.combinationL2 hN I a φ hφ hb hcut) u = PoincareBound.surfaceCombination N I a φ u at hC
    change (smoothL2Embedding N F - PoincareBound.combinationL2 hN I a φ hφ hb hcut) u =
      (smoothL2Embedding N F) u - (PoincareBound.combinationL2 hN I a φ hφ hb hcut) u at hu
    rw [hu, hF, hC]
  rw [he]
  have hm : AEStronglyMeasurable (fun u : CongruenceSurface N =>
      ‖smoothSurfaceFunction F u - PoincareBound.surfaceCombination N I a φ u‖ ^ 2) (quotientArea N) := by
    simpa only [Pi.sub_apply, Pi.pow_apply] using!
      ((smoothSurfaceFunction_memLp F).aestronglyMeasurable.sub
        (PoincareBound.memLp_surfaceCombination hN I a φ hφ hb hcut).aestronglyMeasurable).norm.pow 2
  have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
  rw [quotientArea, integral_map hπ.aemeasurable hm]
  rfl

/-- Every vector of the actual surface Hilbert space admits arbitrarily close finite smooth
Poincaré approximants in the genuine positive Hermitian differential core. -/
lemma exists_poincareCore_approximation {N : ℕ} (hN : 0 < N)
    (f : Lp ℂ 2 (quotientArea N)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ (poincareCoreOperator hN).domain, dist f v < ε := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨g, hgc, hg, hgs, hgm, hge⟩ := exists_smooth_compact_fundamentalDomain f hε3
  let H := interiorSmoothL2 hN hgc hg hgs hgm
  let F := interiorPeriodicSeed g
  obtain ⟨hFs, hFc, hFi, b, B, hb, hFcut⟩ := interiorPeriodicSeed_properties hgc hg hgs
  have hfirst : dist f (smoothL2Embedding N H) ≤ ε / 3 := by
    apply (ENNReal.ofReal_le_ofReal_iff hε3.le).mp
    rw [← Lp.edist_dist, edist_smoothL2Embedding_eq_coordinate]
    have he : (fun w : complexCongruenceDomain N =>
        f (surfaceProjection N (fdCoordinateInclusion N w)) - H.val (fdCoordinateInclusion N w)) =
        (fun w : complexCongruenceDomain N => f (surfaceProjection N (fdCoordinateInclusion N w))) -
          (fun w : complexCongruenceDomain N => g w.val) := by
      funext w
      have hw : fdCoordinateInclusion N w ∈ congruenceDomain N := by
        rw [← range_fdCoordinateInclusion]
        exact mem_range_self w
      rw [show H.val (fdCoordinateInclusion N w) = g (fdCoordinateInclusion N w : ℂ) from
        interiorSmoothL2_on_domain hN hgc hg hgs hgm hw]
      rfl
    rw [he]
    exact hge
  let b₀ := b / 4
  let B₀ := 2 * max B b
  let M := 1 + Real.pi / ((N : ℝ) * b₀)
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hδ : 0 < (ε / 3) ^ 2 / M := div_pos (sq_pos_of_pos hε3) hM
  obtain ⟨I, φ, hφ, hφcut, herr⟩ := exists_smooth_finite_seed_strip_approximation hFc
    (fun k z => horizontalPeriodization_translate _ k z) hb hFcut hδ
  let C := PoincareBound.combinationL2 hN I (fun _ => 1) φ (fun n hn => (hφ n hn).continuous) hb₀ hφcut
  have hCmem : C ∈ (poincareCoreOperator hN).domain :=
    combinationL2_mem_poincareCoreDomain hN I (fun _ => 1) φ hφ hb₀ hφcut
  let G := PoincareBound.seedCombination I (fun _ => 1) φ
  have hGc : Continuous G := PoincareBound.seedCombination_continuous I (fun _ => 1) φ
    (fun n hn => (hφ n hn).continuous)
  have hGi : ∀ (h : effectiveInfinity N) z, G (h • z) = G z :=
    PoincareBound.seedCombination_periodic I (fun _ => 1) φ
  have hGcut : ∀ z, G z ≠ 0 → b₀ ≤ z.im ∧ z.im ≤ B₀ :=
    PoincareBound.seedCombination_heightSupport I (fun _ => 1) φ hφcut
  have hFcut₀ : ∀ z, F z ≠ 0 → b₀ ≤ z.im ∧ z.im ≤ B₀ := by
    intro z hz
    have hh := hFcut z hz
    have hmB := le_max_left B b
    have hmb := le_max_right B b
    change b / 4 ≤ z.im ∧ z.im ≤ 2 * max B b
    constructor <;> linarith
  have hpeq : PoincareBound.periodization N G = PoincareBound.seriesCombination N I (fun _ => 1) φ := by
    funext z
    exact (PoincareBound.seriesCombination_eq_periodization hN I (fun _ => 1) φ hb₀
      (fun n hn y hy => (hφcut n hn y hy).1) z).symm
  have hGLp : MemLp (PoincareBound.periodization N G) 2 (volume.restrict (congruenceDomain N)) := by
    rw [hpeq]
    exact memLp_finsetSum I (fun n hn =>
      (memLp_series_fundamentalDomain hN n (hφ n hn).continuous hb₀ (hφcut n hn)).const_mul 1)
  have hFLp : MemLp (PoincareBound.periodization N F) 2 (volume.restrict (congruenceDomain N)) := H.property.2.2
  have hbound := periodization_difference_integral_norm_sq_le hN hFc hGc hFi hGi hb₀ hFcut₀ hGcut hFLp hGLp
  rw [hpeq] at hbound
  have hsq : ‖smoothL2Embedding N H - C‖ ^ 2 ≤ (ε / 3) ^ 2 := by
    rw [norm_smooth_sub_combination_sq hN H I (fun _ => 1) φ
      (fun n hn => (hφ n hn).continuous) hb₀ hφcut]
    calc
      _ ≤ M * (∫ z in standardStrip, ‖F z - G z‖ ^ 2) := hbound
      _ ≤ M * ((ε / 3) ^ 2 / M) := mul_le_mul_of_nonneg_left herr hM.le
      _ = (ε / 3) ^ 2 := mul_div_cancel₀ _ hM.ne'
  have hsecond : dist (smoothL2Embedding N H) C ≤ ε / 3 := by
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (smoothL2Embedding N H - C)]
  refine ⟨C, hCmem, ?_⟩
  have htriangle := dist_triangle f (smoothL2Embedding N H) C
  linarith

/-- The domain of the actual positive Hermitian Poincaré differential core is dense in true surface
`L²`, through explicit compact interior localization and finite Fourier-height synthesis. -/
lemma poincareCoreOperator_dense_domain {N : ℕ} (hN : 0 < N) :
    Dense ((poincareCoreOperator hN).domain : Set (Lp ℂ 2 (quotientArea N))) := by
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨v, hv, he⟩ := exists_poincareCore_approximation hN f hε
  exact ⟨v, ⟨by simpa only [Metric.mem_ball, dist_comm] using he, hv⟩⟩

end Erdos287.MaassPoincare
