module

public import Erdos287.MaassPoincare.FormJet.Linearity
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

namespace Erdos287.MaassPoincare.FormJet

open MeasureTheory Set

noncomputable section

variable {N : ℕ} (hN : 0 < N)

lemma core_green (x : (surfacePositiveCore hN).FormCore) :
    ((surfacePositiveCore hN).coreInclusion x, (surfacePositiveCore hN).coreOperator x) ∈ greenPairs N :=
  poincareCoreGraph_le_greenPairs hN (poincareCoreOperator_mem_graph hN x)

/-- The unique genuine smooth function representing a vector of the actual form core. -/
def coreSmooth (x : (surfacePositiveCore hN).FormCore) : smoothL2Domain N :=
  (core_green hN x).choose

lemma coreSmooth_spec (x : (surfacePositiveCore hN).FormCore) :
    (surfacePositiveCore hN).coreInclusion x = smoothL2Embedding N (coreSmooth hN x) ∧
      ∀ F : smoothL2Domain N,
        IntegrableOn (dirichletDensity (coreSmooth hN x).val F.val) (congruenceDomain N) ∧
        inner ℂ (smoothL2Embedding N F) ((surfacePositiveCore hN).coreOperator x) =
          ∫ z in congruenceDomain N, dirichletDensity (coreSmooth hN x).val F.val z :=
  (core_green hN x).choose_spec

@[simp] lemma coreSmooth_embedding (x : (surfacePositiveCore hN).FormCore) :
    smoothL2Embedding N (coreSmooth hN x) = (surfacePositiveCore hN).coreInclusion x :=
  (coreSmooth_spec hN x).1.symm

/-- Choosing the genuine smooth core representative respects its actual linear structure. -/
def coreSmoothMap : (surfacePositiveCore hN).FormCore →ₗ[ℂ] smoothL2Domain N where
  toFun := coreSmooth hN
  map_add' x y := by
    apply smoothL2Embedding_injective N
    simp only [map_add, coreSmooth_embedding]
  map_smul' c x := by
    apply smoothL2Embedding_injective N
    simp only [map_smul, coreSmooth_embedding, RingHom.id_apply]

lemma coreSmooth_energy (x : (surfacePositiveCore hN).FormCore) :
    IntegrableOn (PeriodizationEnergy.energy (coreSmooth hN x).val) (congruenceDomain N) :=
  ((coreSmooth_spec hN x).2 (coreSmooth hN x)).1.re

lemma coreSmooth_norm_sq (x : (surfacePositiveCore hN).FormCore) :
    ‖x‖ ^ 2 = ‖smoothL2Embedding N (coreSmooth hN x)‖ ^ 2 +
      ∫ z in congruenceDomain N, PeriodizationEnergy.energy (coreSmooth hN x).val z := by
  have hgreen := (coreSmooth_spec hN x).2 (coreSmooth hN x)
  have he : RCLike.re (inner ℂ ((surfacePositiveCore hN).coreOperator x)
      ((surfacePositiveCore hN).coreInclusion x)) =
      ∫ z in congruenceDomain N, PeriodizationEnergy.energy (coreSmooth hN x).val z := by
    rw [inner_re_symm, ← coreSmooth_embedding hN x, hgreen.2, ← integral_re hgreen.1]
    rfl
  have hn := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [HilbertResolvent.PositiveCore.formCore_inner, HilbertResolvent.PositiveCore.formInner,
    map_add, inner_self_eq_norm_sq, he, ← coreSmooth_embedding hN x] at hn
  exact hn.symm

/-- The original geometric form core embeds isometrically into the concrete value-and-gradient
Hilbert space. Its norm is precisely the proved surface `L²` plus Dirichlet energy. -/
def coreJet : (surfacePositiveCore hN).FormCore →ₗᵢ[ℂ] Hilbert N where
  toFun x := jet (coreSmooth hN x) (coreSmooth_energy hN x)
  map_add' x y := by
    have he : coreSmooth hN (x + y) = coreSmooth hN x + coreSmooth hN y := (coreSmoothMap hN).map_add x y
    simp only [he]
    exact jet_add _ _ _ _ _
  map_smul' c x := by
    have he : coreSmooth hN (c • x) = c • coreSmooth hN x := (coreSmoothMap hN).map_smul c x
    simp only [he]
    exact jet_smul _ _ _ _
  norm_map' x := by
    change ‖jet (coreSmooth hN x) (coreSmooth_energy hN x)‖ = ‖x‖
    have he := jet_norm_sq (coreSmooth hN x) (coreSmooth_energy hN x)
    rw [← coreSmooth_norm_sq hN x] at he
    nlinarith [norm_nonneg (jet (coreSmooth hN x) (coreSmooth_energy hN x)), norm_nonneg x]

/-- The actual completed surface form domain has a concrete isometric value-and-gradient model. -/
def completionJet : SurfaceFormDomain hN →ₗᵢ[ℂ] Hilbert N := (coreJet hN).fromCompletion

@[simp] lemma completionJet_coe (x : (surfacePositiveCore hN).FormCore) :
    completionJet hN (x : SurfaceFormDomain hN) = coreJet hN x :=
  (coreJet hN).fromCompletion_apply_coe x

lemma coreJet_closure_subset_completion_range :
    closure (Set.range (coreJet hN)) ⊆ Set.range (completionJet hN) := by
  apply closure_minimal
  · rintro _ ⟨x, rfl⟩
    exact ⟨(x : SurfaceFormDomain hN), completionJet_coe hN x⟩
  · exact (completionJet hN).isometry.isClosedEmbedding.isClosed_range

/-- Projection of a genuine Hilbert jet to its actual surface value. -/
def valueMap (N : ℕ) : Hilbert N →L[ℂ] Lp ℂ 2 (quotientArea N) where
  toLinearMap := WithLp.fstₗ 2 ℂ _ _
  cont := WithLp.continuous_fst 2 _ _

@[simp] lemma valueMap_jet {N : ℕ} (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N)) :
    valueMap N (jet F hE) = smoothL2Embedding N F := rfl

lemma valueMap_completionJet (v : SurfaceFormDomain hN) :
    valueMap N (completionJet hN v) = (surfaceEnergyEmbedding hN).j v := by
  refine UniformSpace.Completion.induction_on v ?_ ?_
  · exact isClosed_eq ((valueMap N).continuous.comp (completionJet hN).continuous)
      (surfaceEnergyEmbedding hN).j.continuous
  · intro x
    rw [completionJet_coe]
    change valueMap N (jet (coreSmooth hN x) (coreSmooth_energy hN x)) =
      (surfacePositiveCore hN).inclusion (x : SurfaceFormDomain hN)
    rw [valueMap_jet, coreSmooth_embedding, HilbertResolvent.PositiveCore.inclusion_coe]

/-- The concrete jet-closure criterion gives a true vector in the original completed surface form
domain, retaining the exact actual value and Dirichlet norm. -/
lemma exists_formLift_of_jet_mem_closure (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hclosure : jet F hE ∈ closure (Set.range (coreJet hN))) :
    ∃ v : SurfaceFormDomain hN, (surfaceEnergyEmbedding hN).j v = smoothL2Embedding N F ∧
      completionJet hN v = jet F hE ∧
      ‖v‖ ^ 2 = ‖smoothL2Embedding N F‖ ^ 2 +
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  obtain ⟨v, hv⟩ := coreJet_closure_subset_completion_range hN hclosure
  refine ⟨v, ?_, hv, ?_⟩
  · rw [← valueMap_completionJet hN v, hv, valueMap_jet]
  · rw [← (completionJet hN).norm_map v, hv, jet_norm_sq]

lemma exists_formLift_of_jet_approximation (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ x : (surfacePositiveCore hN).FormCore,
      dist (jet F hE) (coreJet hN x) < ε) :
    ∃ v : SurfaceFormDomain hN, (surfaceEnergyEmbedding hN).j v = smoothL2Embedding N F ∧
      completionJet hN v = jet F hE ∧
      ‖v‖ ^ 2 = ‖smoothL2Embedding N F‖ ^ 2 +
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  apply exists_formLift_of_jet_mem_closure hN F hE
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x, hx⟩ := happrox ε hε
  exact ⟨coreJet hN x, Set.mem_range_self x, hx⟩

end

end Erdos287.MaassPoincare.FormJet
