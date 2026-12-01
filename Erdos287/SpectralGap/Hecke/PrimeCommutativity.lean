module

public import Erdos287.SpectralGap.Hecke.SmoothAction

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare CuspNormalizer TauCetiPort.Hecke

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem smoothHeckeCorrespondence_comm {N p q : ℕ} (hN : 0 < N)
    (hp : p.Prime) (hq : q.Prime) (hpN : p.Coprime N) (hqN : q.Coprime N)
    (hpq : p.Coprime q) (F : smoothL2Domain N) :
    smoothHeckeCorrespondence hN hp.pos (smoothHeckeCorrespondence hN hq.pos F) =
      smoothHeckeCorrespondence hN hq.pos (smoothHeckeCorrespondence hN hp.pos F) := by
  apply Subtype.ext
  rw [smoothHeckeCorrespondence_val hN hp hpN, smoothHeckeCorrespondence_val hN hq hqN,
    smoothHeckeCorrespondence_val hN hq hqN, smoothHeckeCorrespondence_val hN hp hpN]
  apply normalisedPrimeFunction_comm hp.pos hq.pos hpq F.val
  intro t z
  simpa only [realEmbedding_smul, gammaEffectiveProjection_smul, MaassPoincare.translation] using
    F.property.1 (gammaEffectiveProjection N (translation N t)) z

/-- The original quotient-area Hecke operators at distinct good primes commute. -/
theorem heckeCorrespondence_commute {N p q : ℕ} (hN : 0 < N)
    (hp : p.Prime) (hq : q.Prime) (hpN : p.Coprime N) (hqN : q.Coprime N)
    (hpq : p.Coprime q) :
    Commute (heckeCorrespondence hN hp.pos) (heckeCorrespondence hN hq.pos) := by
  apply ContinuousLinearMap.ext
  intro u
  refine (smoothL2Embedding_denseRange hN).induction_on u ?_ ?_
  · exact isClosed_eq
      ((heckeCorrespondence hN hp.pos).continuous.comp (heckeCorrespondence hN hq.pos).continuous)
      ((heckeCorrespondence hN hq.pos).continuous.comp (heckeCorrespondence hN hp.pos).continuous)
  · intro F
    change heckeCorrespondence hN hp.pos (heckeCorrespondence hN hq.pos (smoothL2Embedding N F)) =
      heckeCorrespondence hN hq.pos (heckeCorrespondence hN hp.pos (smoothL2Embedding N F))
    rw [← smoothHeckeCorrespondence_embedding, ← smoothHeckeCorrespondence_embedding,
      ← smoothHeckeCorrespondence_embedding, ← smoothHeckeCorrespondence_embedding]
    exact congrArg (smoothL2Embedding N) (smoothHeckeCorrespondence_comm hN hp hq hpN hqN hpq F)

end

end Erdos287.SpectralGap.Hecke
