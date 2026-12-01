import Erdos287.SpectralGap.Residual.CuspPower
import Erdos287.SpectralGap.AllCuspResolvent

namespace Erdos287.SpectralGap.Residual

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The complete original Laplacian eigengraph at a prescribed eigenvalue. -/
def originalEigenSpace {N : ℕ} (hN : 0 < N) (lam : ℂ) :
    Submodule ℂ (Lp ℂ 2 (quotientArea N)) :=
  (surfaceLaplacian hN).graph.comap
    ((LinearMap.id : Lp ℂ 2 (quotientArea N) →ₗ[ℂ] _).prod
      (lam • (LinearMap.id : Lp ℂ 2 (quotientArea N) →ₗ[ℂ] _)))

/-- The actual residual eigenspace inside the original quotient Hilbert space. -/
def residualEigenSpace {N : ℕ} (hN : 0 < N) (lam : ℂ) :
    Submodule ℂ (Lp ℂ 2 (quotientArea N)) :=
  originalEigenSpace hN lam ⊓ (allCuspSurfaceSpace hN)ᗮ

lemma originalEigenSpace_graph {N : ℕ} (hN : 0 < N) (lam : ℂ)
    (u : originalEigenSpace hN lam) : (u.val, lam • u.val) ∈ (surfaceLaplacian hN).graph :=
  u.property

def eigenDomain {N : ℕ} (hN : 0 < N) (lam : ℂ) (u : originalEigenSpace hN lam) :
    (surfaceLaplacian hN).domain :=
  ⟨u.val, LinearPMap.mem_domain_of_mem_graph (originalEigenSpace_graph hN lam u)⟩

lemma eigenDomain_eigen {N : ℕ} (hN : 0 < N) (lam : ℂ) (u : originalEigenSpace hN lam) :
    surfaceLaplacian hN (eigenDomain hN lam u) = lam • u.val :=
  ((LinearPMap.image_iff (eigenDomain hN lam u).property).mpr
    (originalEigenSpace_graph hN lam u)).symm

/-- The unique smooth representative, as a linear map on the complete original eigenspace. -/
def eigenSmooth {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :
    originalEigenSpace hN (lam : ℂ) →ₗ[ℂ] smoothL2Domain N where
  toFun u := TauCetiPort.Smooth.smallEigenvectorSmoothRepresentative hN
    (eigenDomain hN (lam : ℂ) u) lam h0 hle (eigenDomain_eigen hN (lam : ℂ) u)
  map_add' u v := by
    apply smoothL2Embedding_injective N
    simp only [map_add, TauCetiPort.Smooth.smallEigenvectorSmoothRepresentative_embedding]
    rfl
  map_smul' c u := by
    apply smoothL2Embedding_injective N
    simp only [map_smul, TauCetiPort.Smooth.smallEigenvectorSmoothRepresentative_embedding]
    rfl

lemma eigenSmooth_embedding {N : ℕ} (hN : 0 < N) (lam : ℝ)
    (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) (u : originalEigenSpace hN (lam : ℂ)) :
    smoothL2Embedding N (eigenSmooth hN lam h0 hle u) = u.val :=
  TauCetiPort.Smooth.smallEigenvectorSmoothRepresentative_embedding hN
    (eigenDomain hN (lam : ℂ) u) lam h0 hle (eigenDomain_eigen hN (lam : ℂ) u)

lemma eigenSmooth_laplacian {N : ℕ} (hN : 0 < N) (lam : ℝ)
    (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) (u : originalEigenSpace hN (lam : ℂ)) (z : UpperHalfPlane) :
    hyperbolicLaplacian (eigenSmooth hN lam h0 hle u).val z =
      (lam : ℂ) * (eigenSmooth hN lam h0 hle u).val z :=
  TauCetiPort.Smooth.smallEigenvectorSmoothRepresentative_laplacian hN
    (eigenDomain hN (lam : ℂ) u) lam h0 hle (eigenDomain_eigen hN (lam : ℂ) u) z

lemma cuspChart_eq_of_congruenceClass_eq {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    {g h : SL(2, ℤ)}
    (he : congruenceClass (N := N) (effectiveProjection g) =
      congruenceClass (effectiveProjection h)) :
    modularCuspChart hN F g = modularCuspChart hN F h := by
  have hm : effectiveProjection h * (effectiveProjection g)⁻¹ ∈ effectiveGamma0 N :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact he)
  funext z
  have hh := F.property.1 ⟨effectiveProjection h * (effectiveProjection g)⁻¹, hm⟩
    (effectiveProjection g • (widthDilation hN • z))
  simp only [Subgroup.mk_smul, mul_smul, inv_smul_smul] at hh
  simpa only [effectiveProjection_smul,
    modularCuspChart] using hh.symm

/-- A genuine finite set of integral cusp charts, indexed by the original congruence cosets. -/
def cuspChartRepresentative {N : ℕ} (q : CongruenceCoset N) : SL(2, ℤ) :=
  effectiveRepresentative q.out

lemma cuspChart_eq_representative {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) :
    modularCuspChart hN F g = modularCuspChart hN F
      (cuspChartRepresentative (congruenceClass (N := N) (effectiveProjection g))) := by
  apply cuspChart_eq_of_congruenceClass_eq
  rw [cuspChartRepresentative, effectiveRepresentative_spec]
  exact (Quotient.out_eq _).symm

/-- Actual height-one means as a linear functional on smooth original quotient vectors. -/
def cuspMeanLinear {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) : smoothL2Domain N →ₗ[ℂ] ℂ where
  toFun F := cuspMeanCoefficient hN F g
  map_add' F G := by
    simp only [cuspMeanCoefficient, modularCusp_mean_eq_integral hN _ g zero_lt_one]
    change (∫ x in (0 : ℝ)..1, (F.val (g • (widthDilation hN • horocyclePoint x 1 zero_lt_one)) +
      G.val (g • (widthDilation hN • horocyclePoint x 1 zero_lt_one)))) = _
    apply intervalIntegral.integral_add
    · exact (modularCusp_row_continuous hN F g zero_lt_one).intervalIntegrable 0 1
    · exact (modularCusp_row_continuous hN G g zero_lt_one).intervalIntegrable 0 1
  map_smul' c F := by
    simp only [cuspMeanCoefficient, modularCusp_mean_eq_integral hN _ g zero_lt_one]
    change (∫ x in (0 : ℝ)..1,
      c * F.val (g • (widthDilation hN • horocyclePoint x 1 zero_lt_one))) = _
    exact intervalIntegral.integral_const_mul c _

/-- The actual finite vector of height-one constant terms on the original quotient. -/
def smoothCuspCoefficients {N : ℕ} (hN : 0 < N) :
    smoothL2Domain N →ₗ[ℂ] (CongruenceCoset N → ℂ) :=
  LinearMap.pi (fun q => cuspMeanLinear hN (cuspChartRepresentative q))

lemma cuspMeanCoefficient_eq_finite {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) :
    cuspMeanCoefficient hN F g =
      smoothCuspCoefficients hN F (congruenceClass (N := N) (effectiveProjection g)) := by
  change heightFourierCoefficient (modularCuspChart hN F g) 0 1 = _
  rw [cuspChart_eq_representative hN F g]
  rfl

/-- Finite genuine cusp means detect the complete all-cusp condition on every original
subthreshold eigenfunction. -/
theorem allCuspidal_iff_finiteCuspCoefficients_zero {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N) {r : ℝ} (hr : 0 < r)
    (hF : ∀ z, hyperbolicLaplacian F.val z =
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) * F.val z) :
    IsAllCuspidal hN F ↔ smoothCuspCoefficients hN F = 0 := by
  rw [allCuspidal_iff_cuspMeanCoefficient_zero hN F hr hF]
  refine ⟨fun hc => funext (fun q => hc (cuspChartRepresentative q)), fun hc g => ?_⟩
  rw [cuspMeanCoefficient_eq_finite hN F g, hc]
  rfl

/-- The actual constant-term vector of an arbitrary vector in the original small eigenspace. -/
def eigenCuspCoefficients {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :
    originalEigenSpace hN (lam : ℂ) →ₗ[ℂ] (CongruenceCoset N → ℂ) :=
  (smoothCuspCoefficients hN).comp (eigenSmooth hN lam h0 hle)

/-- The residual restriction keeps its genuine Hilbert-space orthogonality condition. -/
def residualCuspCoefficients {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) :
    residualEigenSpace hN (lam : ℂ) →ₗ[ℂ] (CongruenceCoset N → ℂ) :=
  (eigenCuspCoefficients hN lam h0 hle).comp
    (Submodule.inclusion (show residualEigenSpace hN (lam : ℂ) ≤ originalEigenSpace hN (lam : ℂ)
      from inf_le_left))

/-- Every genuine subthreshold residual vector is detected by its finite actual cusp means. -/
theorem residualCuspCoefficients_injective {N : ℕ} (hN : 0 < N) (lam : ℝ)
    (h0 : 0 ≤ lam) (hlt : lam < 1 / 4) :
    Function.Injective (residualCuspCoefficients hN lam h0 hlt.le) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  apply Subtype.ext
  have hcoef : smoothCuspCoefficients hN
      (eigenSmooth hN lam h0 hlt.le ⟨u.val, u.property.1⟩) = 0 := hu
  have hclass : IsAllCuspidal hN (eigenSmooth hN lam h0 hlt.le ⟨u.val, u.property.1⟩) := by
    apply (allCuspidal_iff_finiteCuspCoefficients_zero hN _
      (r := TauCetiPort.Smooth.complementaryOrder lam)
      (Real.sqrt_pos.mpr (sub_pos.mpr hlt)) _).mpr hcoef
    intro z
    rw [TauCetiPort.Smooth.complementaryOrder_eigenvalue hlt.le]
    exact eigenSmooth_laplacian hN lam h0 hlt.le _ z
  have hc : u.val ∈ allCuspSurfaceSpace hN := by
    have hh := smooth_mem_allCuspSurfaceSpace hN _ hclass
    rwa [eigenSmooth_embedding] at hh
  exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hc u.property.2)

/-- The complete original residual eigenspace injects into a concrete finite arithmetic
constant-term space. -/
theorem finiteDimensional_residualEigenSpace {N : ℕ} (hN : 0 < N) (lam : ℝ)
    (h0 : 0 ≤ lam) (hlt : lam < 1 / 4) :
    FiniteDimensional ℂ (residualEigenSpace hN (lam : ℂ)) := by
  letI : NeZero N := ⟨hN.ne'⟩
  letI := Fintype.ofFinite (CongruenceCoset N)
  exact FiniteDimensional.of_injective (residualCuspCoefficients hN lam h0 hlt.le)
    (residualCuspCoefficients_injective hN lam h0 hlt)

end

end Erdos287.SpectralGap.Residual
