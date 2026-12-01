module

public import Erdos287.SpectralGap.CuspTestForm

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ComplexConjugate

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma jet_inner {N : ℕ} (F G : smoothL2Domain N)
    (hF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hG : IntegrableOn (PeriodizationEnergy.energy G.val) (congruenceDomain N)) :
    inner ℂ (FormJet.jet F hF) (FormJet.jet G hG) =
      inner ℂ (smoothL2Embedding N F) (smoothL2Embedding N G) +
        ∫ z in congruenceDomain N, dirichletDensity G.val F.val z := by
  have hi (d : ℂ) (hd : d = 1 ∨ d = Complex.I) :
      IntegrableOn (fun z => FormJet.weightedDerivative G.val d z *
        conj (FormJet.weightedDerivative F.val d z)) (congruenceDomain N) := by
    apply (L2.integrable_inner (𝕜 := ℂ) (FormJet.gradientLp F hF d hd)
      (FormJet.gradientLp G hG d hd)).congr
    filter_upwards [FormJet.gradientLp_coe_ae F hF d hd,
      FormJet.gradientLp_coe_ae G hG d hd] with z hzF hzG
    rw [RCLike.inner_apply, hzF, hzG]
  have he (d : ℂ) (hd : d = 1 ∨ d = Complex.I) :
      inner ℂ (FormJet.gradientLp F hF d hd) (FormJet.gradientLp G hG d hd) =
      ∫ z in congruenceDomain N, FormJet.weightedDerivative G.val d z *
        conj (FormJet.weightedDerivative F.val d z) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [FormJet.gradientLp_coe_ae F hF d hd,
      FormJet.gradientLp_coe_ae G hG d hd] with z hzF hzG
    rw [RCLike.inner_apply, hzF, hzG]
  simp only [FormJet.jet, WithLp.prod_inner_apply]
  rw [he 1 (Or.inl rfl), he Complex.I (Or.inr rfl), ← integral_add (hi 1 (Or.inl rfl))
    (hi Complex.I (Or.inr rfl))]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [FormJet.weightedDerivative, dirichletDensity, Complex.real_smul, map_mul,
    Complex.conj_ofReal, Complex.ofReal_pow]
  ring

/-- The completed form pairing with an actual smooth jet is the original core Green pairing. -/
lemma form_inner_core_smoothJet {N : ℕ} (hN : 0 < N) (P : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy P.val) (congruenceDomain N))
    (v : SurfaceFormDomain hN) (hjet : FormJet.completionJet hN v = FormJet.jet P hE)
    (w : (surfacePositiveCore hN).FormCore) :
    inner ℂ (w : SurfaceFormDomain hN) v =
      inner ℂ ((surfacePositiveCore hN).coreInclusion w) (smoothL2Embedding N P) +
        inner ℂ ((surfacePositiveCore hN).coreOperator w) (smoothL2Embedding N P) := by
  rw [← (FormJet.completionJet hN).inner_map_map, FormJet.completionJet_coe, hjet]
  change inner ℂ (FormJet.jet (FormJet.coreSmooth hN w) (FormJet.coreSmooth_energy hN w))
    (FormJet.jet P hE) = _
  rw [jet_inner, FormJet.coreSmooth_embedding]
  congr 1
  have hg := (FormJet.coreSmooth_spec hN w).2 P
  calc
    _ = conj (∫ z in congruenceDomain N, dirichletDensity (FormJet.coreSmooth hN w).val P.val z) := by
      rw [← integral_conj]
      apply integral_congr_ae
      filter_upwards [] with z
      exact (dirichletDensity_conj (FormJet.coreSmooth hN w).val P.val z).symm
    _ = conj (inner ℂ (smoothL2Embedding N P) ((surfacePositiveCore hN).coreOperator w)) :=
      congrArg conj hg.2.symm
    _ = _ := inner_conj_symm _ _

set_option maxHeartbeats 600000 in
/-- A genuine smooth form vector satisfying the actual core adjoint equation belongs to the
original Friedrichs Laplacian graph. -/
theorem surface_graph_of_smoothForm_core_pairing {N : ℕ} (hN : 0 < N) (P : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy P.val) (congruenceDomain N))
    (v : SurfaceFormDomain hN)
    (hv : (surfaceEnergyEmbedding hN).j v = smoothL2Embedding N P)
    (hjet : FormJet.completionJet hN v = FormJet.jet P hE)
    (Q : Lp ℂ 2 (quotientArea N))
    (hpair : ∀ w : (surfacePositiveCore hN).FormCore,
      inner ℂ ((surfacePositiveCore hN).coreOperator w) (smoothL2Embedding N P) =
        inner ℂ ((surfacePositiveCore hN).coreInclusion w) Q) :
    (smoothL2Embedding N P, Q) ∈ (surfaceLaplacian hN).graph := by
  have he : v = (surfaceEnergyEmbedding hN).j.adjoint (smoothL2Embedding N P + Q) := by
    apply sub_eq_zero.mp
    apply UniformSpace.Completion.denseRange_coe.eq_zero_of_inner_right ℂ
    intro w
    rw [inner_sub_right, form_inner_core_smoothJet hN P hE v hjet,
      ContinuousLinearMap.adjoint_inner_right]
    change _ - inner ℂ ((surfacePositiveCore hN).inclusion (w : SurfaceFormDomain hN))
      (smoothL2Embedding N P + Q) = 0
    rw [HilbertResolvent.PositiveCore.inclusion_coe, inner_add_right, hpair, sub_self]
  have hr : surfaceResolvent hN (smoothL2Embedding N P + Q) = smoothL2Embedding N P := by
    change (surfaceEnergyEmbedding hN).j
      ((surfaceEnergyEmbedding hN).j.adjoint (smoothL2Embedding N P + Q)) = _
    rw [← he, hv]
  have hd : smoothL2Embedding N P ∈ (surfaceLaplacian hN).domain := ⟨_, hr⟩
  apply (LinearPMap.image_iff hd).mp
  apply surfaceResolvent_injective hN
  have ho := (surfaceEnergyEmbedding hN).operator_coordinates ⟨smoothL2Embedding N P, hd⟩
  change surfaceResolvent hN (surfaceLaplacian hN ⟨smoothL2Embedding N P, hd⟩ +
    smoothL2Embedding N P) = smoothL2Embedding N P at ho
  rw [map_add] at hr ho
  exact (add_right_cancel (ho.trans ((add_comm _ _).trans hr).symm)).symm

end

end Erdos287.SpectralGap
