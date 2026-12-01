module

public import Erdos287.MaassPoincare.CuspTransport.CoreCover

@[expose] public section

namespace Erdos287.MaassPoincare.CuspTransport

open MeasureTheory Set CuspNormalizer

noncomputable section

variable {u v : ℕ} (w : Data u v) (hu : 0 < u) (hv : 0 < v)

@[simp] lemma unitary_inverse_apply (f : Lp ℂ 2 (quotientArea (u * v))) :
    unitary w.inverse hu f = (unitary w hu).symm f := by
  rw [unitary_apply_def, unitary_symm_apply_def]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving f (surfaceEquiv_measurePreserving w.inverse hu),
    Lp.coeFn_compMeasurePreserving f (surfaceEquiv_symm_measurePreserving w hu)] with q hq hq'
  exact hq.trans ((congrArg f (surfaceEquiv_inverse_apply w hu q)).trans hq'.symm)

lemma integral_energy_smoothPullback (F : smoothL2Domain (u * v))
    (hI : IntegrableOn (dirichletDensity F.val F.val) (congruenceDomain (u * v))) :
    (∫ z in congruenceDomain (u * v), PeriodizationEnergy.energy (smoothPullback w hu F).val z) =
      ∫ z in congruenceDomain (u * v), PeriodizationEnergy.energy F.val z := by
  have hIt := (integrable_dirichlet_smoothPullback_iff w hu F F).mpr hI
  have he := congrArg Complex.re (integral_dirichlet_smoothPullback w hu F F)
  change RCLike.re (∫ z in congruenceDomain (u * v),
    dirichletDensity (smoothPullback w hu F).val (smoothPullback w hu F).val z) =
      RCLike.re (∫ z in congruenceDomain (u * v), dirichletDensity F.val F.val z) at he
  rw [← integral_re hIt, ← integral_re hI] at he
  exact he

/-- Every actual Poincaré form-core vector has a genuine transported vector in the original form
completion. The concrete support normalization and true `H¹` Fourier approximation pay all density. -/
lemma exists_coreFormTransport (x : (surfacePositiveCore (Nat.mul_pos hu hv)).FormCore) :
    ∃ q : SurfaceFormDomain (Nat.mul_pos hu hv),
      (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j q =
        unitary w hu ((surfacePositiveCore (Nat.mul_pos hu hv)).coreInclusion x) ∧ ‖q‖ = ‖x‖ := by
  let F := FormJet.coreSmooth (Nat.mul_pos hu hv) x
  let TF := smoothPullback w hu F
  have hcover : HasHeightCover (u * v) TF.val := coreSmooth_hasHeightCover w hu hv x
  obtain ⟨χ, a, A, hχ, _hχpos, ha, hχcut, hχcover⟩ :=
    exists_denominator_of_heightCover (Nat.mul_pos hu hv) TF hcover
  obtain ⟨hE, q, hj, _hjet, hn⟩ := exists_formLift_of_periodic_denominator
    (Nat.mul_pos hu hv) TF hχ ha hχcut hχcover
  have hI := ((FormJet.coreSmooth_spec (Nat.mul_pos hu hv) x).2 F).1
  have henergy := integral_energy_smoothPullback w hu F hI
  have hvalue : (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j q =
      unitary w hu ((surfacePositiveCore (Nat.mul_pos hu hv)).coreInclusion x) := by
    rw [hj]
    change smoothL2Embedding (u * v) (smoothPullback w hu F) = _
    rw [smoothL2Embedding_smoothPullback]
    exact congrArg (unitary w hu) (FormJet.coreSmooth_embedding (Nat.mul_pos hu hv) x)
  refine ⟨q, hvalue, ?_⟩
  change ‖q‖ ^ 2 = ‖smoothL2Embedding (u * v) (smoothPullback w hu F)‖ ^ 2 +
    (∫ z in congruenceDomain (u * v), PeriodizationEnergy.energy (smoothPullback w hu F).val z) at hn
  rw [smoothL2Embedding_smoothPullback, unitary_norm, henergy] at hn
  change ‖q‖ ^ 2 = ‖smoothL2Embedding (u * v) (FormJet.coreSmooth (Nat.mul_pos hu hv) x)‖ ^ 2 +
    (∫ z in congruenceDomain (u * v), PeriodizationEnergy.energy (FormJet.coreSmooth (Nat.mul_pos hu hv) x).val z) at hn
  rw [← FormJet.coreSmooth_norm_sq (Nat.mul_pos hu hv) x] at hn
  nlinarith [norm_nonneg q, norm_nonneg x]

def coreFormTransportValue (x : (surfacePositiveCore (Nat.mul_pos hu hv)).FormCore) :
    SurfaceFormDomain (Nat.mul_pos hu hv) := (exists_coreFormTransport w hu hv x).choose

lemma coreFormTransportValue_spec (x : (surfacePositiveCore (Nat.mul_pos hu hv)).FormCore) :
    (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j (coreFormTransportValue w hu hv x) =
      unitary w hu ((surfacePositiveCore (Nat.mul_pos hu hv)).coreInclusion x) ∧
      ‖coreFormTransportValue w hu hv x‖ = ‖x‖ :=
  (exists_coreFormTransport w hu hv x).choose_spec

/-- The actual normalizer transports the original form core isometrically into its genuine form
completion. Linearity follows from injectivity of the proved surface energy inclusion. -/
def coreFormTransport : (surfacePositiveCore (Nat.mul_pos hu hv)).FormCore →ₗᵢ[ℂ]
    SurfaceFormDomain (Nat.mul_pos hu hv) where
  toFun := coreFormTransportValue w hu hv
  map_add' x y := by
    apply (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).injective
    simp only [map_add, (coreFormTransportValue_spec w hu hv _).1]
  map_smul' c x := by
    apply (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).injective
    simp only [map_smul, (coreFormTransportValue_spec w hu hv _).1, RingHom.id_apply]
  norm_map' x := (coreFormTransportValue_spec w hu hv x).2

/-- The real matrix action extends to an isometry of the original closed surface form domain. -/
def formTransport : SurfaceFormDomain (Nat.mul_pos hu hv) →ₗᵢ[ℂ] SurfaceFormDomain (Nat.mul_pos hu hv) :=
  (coreFormTransport w hu hv).fromCompletion

lemma formTransport_value (q : SurfaceFormDomain (Nat.mul_pos hu hv)) :
    (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j (formTransport w hu hv q) =
      unitary w hu ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j q) := by
  refine UniformSpace.Completion.induction_on q ?_ ?_
  · exact isClosed_eq ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j.continuous.comp
      (formTransport w hu hv).continuous) ((unitary w hu).continuous.comp
        (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j.continuous)
  · intro x
    change (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j
      ((coreFormTransport w hu hv).fromCompletion (x : SurfaceFormDomain (Nat.mul_pos hu hv))) = _
    rw [LinearIsometry.fromCompletion_apply_coe]
    change (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j (coreFormTransportValue w hu hv x) =
      unitary w hu ((surfacePositiveCore (Nat.mul_pos hu hv)).inclusion (x : SurfaceFormDomain (Nat.mul_pos hu hv)))
    rw [HilbertResolvent.PositiveCore.inclusion_coe]
    exact (coreFormTransportValue_spec w hu hv x).1

lemma formTransport_inverse (q : SurfaceFormDomain (Nat.mul_pos hu hv)) :
    formTransport w.inverse hu hv (formTransport w hu hv q) = q := by
  apply (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).injective
  rw [formTransport_value, formTransport_value, unitary_inverse_apply, LinearIsometryEquiv.symm_apply_apply]

lemma formTransport_inverse' (q : SurfaceFormDomain (Nat.mul_pos hu hv)) :
    formTransport w hu hv (formTransport w.inverse hu hv q) = q := by
  apply (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).injective
  rw [formTransport_value, formTransport_value, unitary_inverse_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The genuine Atkin–Lehner unitary on the original completed Dirichlet form domain. -/
def formUnitary : SurfaceFormDomain (Nat.mul_pos hu hv) ≃ₗᵢ[ℂ] SurfaceFormDomain (Nat.mul_pos hu hv) where
  toLinearMap := (formTransport w hu hv).toLinearMap
  invFun := formTransport w.inverse hu hv
  left_inv := formTransport_inverse w hu hv
  right_inv := formTransport_inverse' w hu hv
  norm_map' := (formTransport w hu hv).norm_map

lemma formUnitary_value (q : SurfaceFormDomain (Nat.mul_pos hu hv)) :
    (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j (formUnitary w hu hv q) =
      unitary w hu ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j q) :=
  formTransport_value w hu hv q

lemma formUnitary_inner_left (q r : SurfaceFormDomain (Nat.mul_pos hu hv)) :
    inner ℂ (formUnitary w hu hv q) r = inner ℂ q ((formUnitary w hu hv).symm r) :=
  (formUnitary w hu hv).inner_map_eq_flip q r

lemma formUnitary_symm_value (q : SurfaceFormDomain (Nat.mul_pos hu hv)) :
    (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j ((formUnitary w hu hv).symm q) =
      (unitary w hu).symm ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j q) := by
  change (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j (formTransport w.inverse hu hv q) = _
  simpa only [unitary_inverse_apply] using! formTransport_value w.inverse hu hv q

end

end Erdos287.MaassPoincare.CuspTransport
