module

public import Erdos287.SpectralGap.Hecke.TraceForm
public import Erdos287.SpectralGap.Hecke.SharpTrace

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

lemma levelPullback_adjoint_pullback {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u : Lp ℂ 2 (quotientArea N)) :
    (levelPullback hNM hM).adjoint (levelPullback hNM hM u) = (levelDegree N M : ℂ) • u := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, levelPullback_inner, inner_smul_right]

theorem levelFormTrace_norm_sq_le {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (v : SurfaceFormDomain hM) :
    ‖levelFormTrace hN hM hNM v‖ ^ 2 ≤ (levelDegree N M : ℝ) * ‖v‖ ^ 2 := by
  refine UniformSpace.Completion.induction_on v ?_ ?_
  · exact isClosed_le ((levelFormTrace hN hM hNM).continuous.norm.pow 2)
      ((continuous_norm.pow 2).const_mul (levelDegree N M : ℝ))
  · intro x
    change ‖(coreTraceForm hN hM hNM).fromCompletion (x : SurfaceFormDomain hM)‖ ^ 2 ≤ _
    rw [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
    exact (coreTraceFormValue_spec hN hM hNM x).2

lemma levelFormTrace_opNorm_le {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) :
    ‖levelFormTrace hN hM hNM‖ ≤ Real.sqrt (levelDegree N M : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  have hs := levelFormTrace_norm_sq_le hN hM hNM v
  have hd := Real.sq_sqrt (show (0 : ℝ) ≤ levelDegree N M from Nat.cast_nonneg _)
  have he : (Real.sqrt (levelDegree N M : ℝ) * ‖v‖) ^ 2 =
      (levelDegree N M : ℝ) * ‖v‖ ^ 2 := by rw [mul_pow, hd]
  nlinarith [norm_nonneg (levelFormTrace hN hM hNM v),
    mul_nonneg (Real.sqrt_nonneg (levelDegree N M : ℝ)) (norm_nonneg v)]

lemma levelFormTrace_pullback {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (v : SurfaceFormDomain hN) :
    levelFormTrace hN hM hNM (levelFormPullback hN hM hNM v) = (levelDegree N M : ℂ) • v := by
  apply (surfaceEnergyEmbedding hN).injective
  rw [levelFormTrace_value, levelFormPullback_value, levelPullback_adjoint_pullback, map_smul]

/-- The native finite relative trace is the exact Hilbert adjoint on the completed original
Friedrichs form domains. -/
theorem levelFormTrace_adjoint {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) :
    (levelFormTrace hN hM hNM).adjoint = levelFormPullback hN hM hNM := by
  apply adjoint_eq_of_sharp_leftInverse _ _ (levelDegree N M : ℝ) (Nat.cast_nonneg _)
  · exact levelFormPullback_norm_sq_eq hN hM hNM
  · exact levelFormTrace_opNorm_le hN hM hNM
  · intro v
    simpa only [Complex.ofReal_natCast] using levelFormTrace_pullback hN hM hNM v

theorem levelFormPullback_adjoint {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) :
    (levelFormPullback hN hM hNM).adjoint = levelFormTrace hN hM hNM := by
  rw [← levelFormTrace_adjoint hN hM hNM, ContinuousLinearMap.adjoint_adjoint]

lemma inclusion_adjoint_levelPullback {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (u : Lp ℂ 2 (quotientArea N)) :
    (surfaceEnergyEmbedding hM).j.adjoint (levelPullback hNM hM u) =
      levelFormPullback hN hM hNM ((surfaceEnergyEmbedding hN).j.adjoint u) := by
  apply ext_inner_right ℂ
  intro v
  calc
    _ = inner ℂ (levelPullback hNM hM u) ((surfaceEnergyEmbedding hM).j v) :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = inner ℂ u ((levelPullback hNM hM).adjoint ((surfaceEnergyEmbedding hM).j v)) :=
      (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = inner ℂ u ((surfaceEnergyEmbedding hN).j (levelFormTrace hN hM hNM v)) :=
      congrArg (fun w : Lp ℂ 2 (quotientArea N) => inner ℂ u w)
        (levelFormTrace_value hN hM hNM v).symm
    _ = inner ℂ ((surfaceEnergyEmbedding hN).j.adjoint u) (levelFormTrace hN hM hNM v) :=
      (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = _ := by
      have hv : (levelFormPullback hN hM hNM).adjoint v = levelFormTrace hN hM hNM v :=
        congrArg (fun A : SurfaceFormDomain hM →L[ℂ] SurfaceFormDomain hN => A v)
          (levelFormPullback_adjoint hN hM hNM)
      exact (congrArg (fun w : SurfaceFormDomain hN =>
        inner ℂ ((surfaceEnergyEmbedding hN).j.adjoint u) w) hv.symm).trans
          (ContinuousLinearMap.adjoint_inner_right (levelFormPullback hN hM hNM)
            ((surfaceEnergyEmbedding hN).j.adjoint u) v)

/-- The genuine identity degeneracy cover intertwines the original Friedrichs resolvents. -/
theorem surfaceResolvent_levelPullback {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceResolvent hM (levelPullback hNM hM u) = levelPullback hNM hM (surfaceResolvent hN u) := by
  change (surfaceEnergyEmbedding hM).j ((surfaceEnergyEmbedding hM).j.adjoint (levelPullback hNM hM u)) = _
  rw [inclusion_adjoint_levelPullback, levelFormPullback_value]
  rfl

end

end Erdos287.SpectralGap.Hecke
