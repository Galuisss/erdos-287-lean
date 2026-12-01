module

public import Erdos287.SpectralGap.Hecke.TracePairing
public import Erdos287.SpectralGap.Hecke.Correspondence
public import Erdos287.TauCetiPort.Hecke.PrimeTrace

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare CuspNormalizer TauCetiPort.Hecke

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

lemma smooth_realGamma0_invariant {N : ℕ} (F : smoothL2Domain N) :
    ∀ g ∈ realGamma0 N, ∀ z, F.val (g • z) = F.val z := by
  rintro _ ⟨γ, hγ, rfl⟩ z
  simpa only [realEmbedding_smul, gammaEffectiveProjection_smul] using
    F.property.1 (gammaEffectiveProjection N ⟨γ, hγ⟩) z

lemma smoothL2Embedding_eq_of_lift_ae {N : ℕ} (F : smoothL2Domain N)
    (u : Lp ℂ 2 (quotientArea N)) (hu : surfaceL2Lift u =ᵐ[volume] F.val) :
    smoothL2Embedding N F = u := by
  apply ext_inner_left ℂ
  intro v
  rw [surface_inner_eq_lift_integral, surface_inner_eq_lift_integral]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (surfaceL2Lift_smooth_ae F), ae_restrict_of_ae hu] with z hF hu
  rw [hF, hu]

def smoothDilationPullback {N p : ℕ} (hN : 0 < N) (hp : 0 < p) (F : smoothL2Domain N) :
    smoothL2Domain (N * p) := by
  have hi := dilationFunction_invariant hp F.val (smooth_realGamma0_invariant F)
  have hsm := coordinateSmooth_realMobius F.property.2.1 (widthDilation hp)
  refine ⟨dilationFunction hp F.val, hi, hsm, ?_⟩
  have hu := surfaceL2Lift_dilationPullback_ae hN hp (smoothL2Embedding N F)
  have hF := (widthDilation_measurePreserving hp).quasiMeasurePreserving.ae (surfaceL2Lift_smooth_ae F)
  have he : surfaceL2Lift (dilationPullback hN hp (smoothL2Embedding N F)) =ᵐ[volume]
      dilationFunction hp F.val := hu.trans hF
  exact (surfaceL2Lift_memLp_fundamentalDomain _).ae_eq (ae_restrict_of_ae he)

lemma smoothDilationPullback_embedding {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (F : smoothL2Domain N) :
    smoothL2Embedding (N * p) (smoothDilationPullback hN hp F) =
      dilationPullback hN hp (smoothL2Embedding N F) := by
  apply smoothL2Embedding_eq_of_lift_ae
  exact (surfaceL2Lift_dilationPullback_ae hN hp (smoothL2Embedding N F)).trans
    ((widthDilation_measurePreserving hp).quasiMeasurePreserving.ae (surfaceL2Lift_smooth_ae F))

def smoothHeckeCorrespondence {N p : ℕ} (hN : 0 < N) (hp : 0 < p) (F : smoothL2Domain N) :
    smoothL2Domain N :=
  (Real.sqrt (p : ℝ) : ℂ)⁻¹ • smoothLevelTrace (dvd_mul_right N p) (Nat.mul_pos hN hp)
    (smoothDilationPullback hN hp F)

/-- The native Hilbert correspondence acts by its actual smooth finite-cover trace. -/
theorem smoothHeckeCorrespondence_embedding {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (F : smoothL2Domain N) :
    smoothL2Embedding N (smoothHeckeCorrespondence hN hp F) =
      heckeCorrespondence hN hp (smoothL2Embedding N F) := by
  rw [smoothHeckeCorrespondence, map_smul, ← levelPullback_adjoint_smooth,
    smoothDilationPullback_embedding]
  rfl

/-- On every genuine smooth surface function the native operator is exactly the standard
normalised `p+1` Möbius sum. -/
theorem smoothHeckeCorrespondence_val {N p : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hpN : p.Coprime N) (F : smoothL2Domain N) :
    (smoothHeckeCorrespondence hN hp.pos F).val = normalisedPrimeFunction hp.pos F.val := by
  change (fun z => (Real.sqrt (p : ℝ) : ℂ)⁻¹ *
    relativeTrace N (N * p) (dilationFunction hp.pos F.val) z) = _
  rw [relativeTrace_dilationFunction_eq_primeFunction hN hp hpN F.val (smooth_realGamma0_invariant F)]
  rfl

end

end Erdos287.SpectralGap.Hecke
