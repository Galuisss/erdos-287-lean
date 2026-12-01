module

public import Erdos287.SpectralGap.HorizontalUnfolding
public import Erdos287.SpectralGap.CuspHeightTests
public import Erdos287.MaassPoincare.CuspTransport.Covariance

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped Pointwise MatrixGroups ContDiff ComplexConjugate

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma compact_support_coordinate_bounds {F : UpperHalfPlane → ℂ} (hc : HasCompactSupport F) :
    ∃ A b B : ℝ, 0 < b ∧ (∀ z, F z ≠ 0 → |z.re| ≤ A) ∧
      (∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) := by
  by_cases hne : (tsupport F).Nonempty
  · obtain ⟨u, hu, hmin⟩ := hc.exists_isMinOn hne UpperHalfPlane.continuous_im.continuousOn
    obtain ⟨A, hA⟩ := hc.bddAbove_image UpperHalfPlane.continuous_re.abs.continuousOn
    obtain ⟨B, hB⟩ := hc.bddAbove_image UpperHalfPlane.continuous_im.continuousOn
    refine ⟨A, u.im, B, u.im_pos, ?_, ?_⟩
    · intro z hz
      exact hA ⟨z, subset_tsupport F hz, rfl⟩
    · intro z hz
      exact ⟨hmin (subset_tsupport F hz), hB ⟨z, subset_tsupport F hz, rfl⟩⟩
  · refine ⟨0, 1, 1, by norm_num, ?_, ?_⟩ <;> intro z hz <;>
      exact False.elim (hne ⟨z, subset_tsupport F hz⟩)

/-- The concrete compact upper-half-plane seed for a height test at an arbitrary normalized
modular cusp. -/
def cuspOrbitSeed {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) (φ : ℝ → ℂ)
    (z : UpperHalfPlane) : ℂ :=
  windowHeightSeed φ ((widthDilation hN)⁻¹ • (g⁻¹ • z))

lemma cuspOrbitSeed_coordinateSmooth {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) : CoordinateSmooth (cuspOrbitSeed hN g φ) :=
  (coordinateSmooth_realMobius (windowHeightSeed_coordinateSmooth hφ)
    (widthDilation hN)⁻¹).mobius g⁻¹

lemma cuspOrbitSeed_hasCompactSupport {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    {φ : ℝ → ℂ} {a A : ℝ} (ha : 0 < a)
    (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A) : HasCompactSupport (cuspOrbitSeed hN g φ) := by
  let K := g • (widthDilation hN • coordinateBox 2 a A)
  have hK : IsCompact K := ((isCompact_coordinateBox 2 ha A).smul (widthDilation hN)).image
    (continuous_const_smul (g : GL (Fin 2) ℝ))
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal
  · intro z hz
    let w := (widthDilation hN)⁻¹ • (g⁻¹ • z)
    have hn : windowHeightSeed φ w ≠ 0 := hz
    have hw : w ∈ coordinateBox 2 a A :=
      ⟨abs_le.mp (windowHeightSeed_horizontalSupport φ w hn), windowHeightSeed_heightSupport hcut w hn⟩
    refine ⟨widthDilation hN • w, ⟨w, hw, rfl⟩, ?_⟩
    dsimp only [w]
    rw [smul_inv_smul, smul_inv_smul]
  · exact hK.isClosed

set_option maxHeartbeats 400000 in
/-- Every actual cusp height test has a genuine smooth original-surface representative and an
original Friedrichs form lift, with its exact Fourier-height pairing. -/
theorem exists_native_cuspOrbitTest {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {a A : ℝ} (ha : 0 < a)
    (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A) :
    ∃ (P : smoothL2Domain N)
      (hE : IntegrableOn (PeriodizationEnergy.energy P.val) (congruenceDomain N))
      (v : SurfaceFormDomain hN),
      (surfaceEnergyEmbedding hN).j v = smoothL2Embedding N P ∧
      FormJet.completionJet hN v = FormJet.jet P hE ∧
      (∀ z, P.val z = ∑' h : effectiveGamma0 N, cuspOrbitSeed hN g φ (h • z)) ∧
      ∀ F : smoothL2Domain N, inner ℂ (smoothL2Embedding N F) (smoothL2Embedding N P) =
        ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
          (φ y * conj (heightFourierCoefficient (modularCuspChart hN F g) 0 y)) := by
  have hseed := cuspOrbitSeed_coordinateSmooth hN g hφ
  obtain ⟨x, b, B, hb, hx, hc⟩ := compact_support_coordinate_bounds
    (cuspOrbitSeed_hasCompactSupport hN g ha hcut)
  let P := compactOrbitSmooth hN hseed hb hx hc
  obtain ⟨hE, v, hv, hjet⟩ := compactOrbitSmooth_mem_formDomain hN hseed hb hx hc
  refine ⟨P, hE, v, hv, hjet, fun z => compactOrbitSmooth_eq_fullOrbit hN hseed hb hx hc z, ?_⟩
  intro F
  rw [smoothL2Embedding_inner]
  have hunfold := integral_compactOrbit_mul hN hseed hb hx hc
    (Complex.continuous_conj.comp F.property.2.1.continuous)
    (fun h z => congrArg conj (F.property.1 h z))
  change (∫ z in congruenceDomain N, P.val z * conj (F.val z)) = _ at hunfold
  rw [hunfold]
  have hchange := (normalizedCuspAction_measurePreserving hN g).integral_comp
    ((measurableEmbedding_const_smul (g : GL (Fin 2) ℝ)).comp
      (measurableEmbedding_const_smul (widthDilation hN)))
    (fun z => cuspOrbitSeed hN g φ z * conj (F.val z))
  apply Eq.trans hchange.symm
  have he : (fun z => cuspOrbitSeed hN g φ (g • (widthDilation hN • z)) *
      conj (F.val (g • (widthDilation hN • z)))) =
      (fun z => windowHeightSeed φ z * conj (modularCuspChart hN F g z)) := by
    funext z
    simp only [cuspOrbitSeed, inv_smul_smul, modularCuspChart]
  rw [he]
  exact integral_windowHeightSeed_pairing hφ ha hcut
    (modularCuspChart_coordinateSmooth hN F g).continuous (modularCuspChart_periodic hN F g)

end

end Erdos287.SpectralGap
