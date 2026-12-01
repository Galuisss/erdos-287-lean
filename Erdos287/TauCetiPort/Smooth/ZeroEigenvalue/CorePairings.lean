module

public import Erdos287.TauCetiPort.Smooth.ZeroEigenvalue.ProbeEnergy
public import Erdos287.MaassPoincare.FormJet.Core

@[expose] public section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The true completed surface form controls every nonzero compact-height Fourier test by its
energy difference, by density of the genuine differential core. -/
theorem exists_form_poincare_pairing_bound {N : ℕ} (hN : 0 < N) {n : ℤ} (hn : n ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : SurfaceFormDomain hN,
      ‖inner ℂ ((surfaceEnergyEmbedding hN).j v) (poincareL2 hN n hφ hb hcut)‖ ^ 2 ≤
        C * (‖v‖ ^ 2 - ‖(surfaceEnergyEmbedding hN).j v‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_poincare_pairing_energy_bound hN hn hφ hb hbB hcut
  refine ⟨C, hC, fun v => ?_⟩
  refine UniformSpace.Completion.induction_on v ?_ ?_
  · exact isClosed_le (((surfaceEnergyEmbedding hN).j.continuous.inner continuous_const).norm.pow 2)
      (continuous_const.mul ((continuous_norm.pow 2).sub
        ((surfaceEnergyEmbedding hN).j.continuous.norm.pow 2)))
  · intro x
    have h := hbound (FormJet.coreSmooth hN x) (FormJet.coreSmooth_energy hN x)
    change ‖inner ℂ ((surfacePositiveCore hN).inclusion (x : SurfaceFormDomain hN)) _‖ ^ 2 ≤
      C * (‖(x : SurfaceFormDomain hN)‖ ^ 2 -
        ‖(surfacePositiveCore hN).inclusion (x : SurfaceFormDomain hN)‖ ^ 2)
    rw [HilbertResolvent.PositiveCore.inclusion_coe, UniformSpace.Completion.norm_coe,
      ← FormJet.coreSmooth_embedding hN x]
    have he : (∫ z in congruenceDomain N, PeriodizationEnergy.energy (FormJet.coreSmooth hN x).val z) =
        ‖x‖ ^ 2 - ‖smoothL2Embedding N (FormJet.coreSmooth hN x)‖ ^ 2 := by
      linarith [FormJet.coreSmooth_norm_sq hN x]
    rwa [← he]

/-- A zero eigenvector's actual Friedrichs form lift has zero energy difference. -/
lemma zeroEigenvector_form_lift {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (heig : surfaceLaplacian hN u = 0) :
    ∃ v : SurfaceFormDomain hN, (surfaceEnergyEmbedding hN).j v = u.val ∧
      ‖v‖ ^ 2 - ‖(surfaceEnergyEmbedding hN).j v‖ ^ 2 = 0 := by
  let D := surfaceEnergyEmbedding hN
  let v := D.j.adjoint u.val
  have hv : D.j v = u.val := by
    have h := D.operator_coordinates u
    change surfaceResolvent hN (surfaceLaplacian hN u + u.val) = u.val at h
    rw [heig, zero_add] at h
    exact h
  refine ⟨v, hv, ?_⟩
  have hi := D.j.adjoint_inner_left v u.val
  change inner ℂ v v = inner ℂ u.val (D.j v) at hi
  rw [hv] at hi
  have hn : ‖v‖ ^ 2 = ‖u.val‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) v, norm_sq_eq_re_inner (𝕜 := ℂ) u.val, hi]
  rw [hv, hn, sub_self]

/-- Every true zero eigenvector pairs trivially with every genuine nonzero Fourier Poincaré test. -/
theorem zeroEigenvector_poincare_pairing {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (heig : surfaceLaplacian hN u = 0)
    {n : ℤ} (hn : n ≠ 0) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    inner ℂ u.val (poincareL2 hN n hφ hb hcut) = 0 := by
  obtain ⟨v, hv, hnorm⟩ := zeroEigenvector_form_lift hN u heig
  obtain ⟨C, _hC, hbound⟩ := exists_form_poincare_pairing_bound hN hn hφ hb hbB hcut
  have h := hbound v
  rw [hnorm, mul_zero, hv] at h
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (inner ℂ u.val (poincareL2 hN n hφ hb hcut))]

end

end Erdos287.TauCetiPort.Smooth
