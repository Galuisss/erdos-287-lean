module

public import Erdos287.SpectralGap.SurfaceCoefficientCompact
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity

noncomputable section

lemma norm_phase_eq_one (n : ℤ) (x : ℝ) : ‖phase n x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

def boundedPhase (n : ℤ) : BoundedContinuousFunction UpperHalfPlane ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => phase n z.re)
    ((phase_continuous n).comp UpperHalfPlane.continuous_re) 1
    (fun z => (norm_phase_eq_one n z.re).le)

def clippedHeight {b B : ℝ} (hbB : b ≤ B) : C(UpperHalfPlane, Icc b B) :=
  ⟨fun z => projIcc b B hbB z.im, continuous_projIcc.comp UpperHalfPlane.continuous_im⟩

/-- Actual finite Fourier synthesis of compact-interval coefficients, extended by constant height
outside that interval. -/
def clippedFourierSynthesis (I : Finset ℤ) {b B : ℝ} (hbB : b ≤ B)
    (a : I → BoundedContinuousFunction (Icc b B) ℂ) : BoundedContinuousFunction UpperHalfPlane ℂ :=
  ∑ n : I, (a n).compContinuous (clippedHeight hbB) * boundedPhase n

lemma continuous_clippedFourierSynthesis (I : Finset ℤ) {b B : ℝ} (hbB : b ≤ B) :
    Continuous (clippedFourierSynthesis I hbB) := by
  unfold clippedFourierSynthesis
  apply continuous_finsetSum
  intro n hn
  exact ((BoundedContinuousFunction.compContinuousCLM ℂ ℂ (clippedHeight hbB)).continuous.comp
    (continuous_apply n)).mul continuous_const

def clippedPartialSum {N : ℕ} (F : smoothL2Domain N) (I : Finset ℤ)
    {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B) : BoundedContinuousFunction UpperHalfPlane ℂ :=
  clippedFourierSynthesis I hbB (fun n => heightCoefficientRestriction F n hb)

lemma clippedPartialSum_eq {N : ℕ} (F : smoothL2Domain N) (I : Finset ℤ)
    {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B) (z : UpperHalfPlane) (hz : z.im ∈ Icc b B) :
    clippedPartialSum F I hb hbB z = partialSum I F.val z := by
  simp only [clippedPartialSum, clippedFourierSynthesis, BoundedContinuousFunction.sum_apply,
    BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.compContinuous_apply,
    clippedHeight, ContinuousMap.coe_mk, projIcc_of_mem hbB hz, heightCoefficientRestriction,
    BoundedContinuousFunction.mkOfCompact_apply, boundedPhase,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup, coefficient_eq _ z.im_pos]
  change (∑ n : I, heightFourierCoefficient F.val n z.im * phase n z.re) = _
  rw [partialSum]
  simp only [coefficient_eq _ z.im_pos]
  exact Finset.sum_coe_sort I (fun n : ℤ => heightFourierCoefficient F.val n z.im * phase n z.re)

/-- Every actual finite Fourier truncation family with bounded surface mass and energy has compact
closure in the uniform topology after clipping to its genuine positive-height interval. -/
theorem isCompact_closure_clippedPartialSum {N : ℕ} (hN : 0 < N) (I : Finset ℤ)
    {b B C D : ℝ} (hb : 0 < b) (hbB : b < B) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    IsCompact (closure {g | ∃ F : smoothL2Domain N, g = clippedPartialSum F I hb hbB.le ∧
      (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) ≤ C ∧
      IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N) ∧
      (∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) ≤ D}) := by
  let A (n : I) := closure (surfaceHeightCoefficientFamily (N := N) (B := B) n hb C D)
  have hA (n : I) : IsCompact (A n) :=
    isCompact_closure_surfaceHeightCoefficientFamily hN n hb hbB hC hD
  have hK := (isCompact_univ_pi hA).image (continuous_clippedFourierSynthesis I hbB.le)
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal
  · rintro g ⟨F, rfl, hmass, hE, henergy⟩
    refine ⟨fun n => heightCoefficientRestriction F n hb, ?_, rfl⟩
    intro n hn
    exact subset_closure ⟨F, rfl, hmass, hE, henergy⟩
  · exact hK.isClosed

end

end Erdos287.SpectralGap
