/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
module

public import Erdos287.TauCetiPort.Hecke.PrimeCommutativity
public import Erdos287.TauCetiPort.Hecke.IntegerTrace

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open MaassPoincare CuspNormalizer SpectralGap
open scoped MatrixGroups

noncomputable section

theorem dilationFunction_invariant {N p : ℕ} (hp : 0 < p) (f : UpperHalfPlane → ℂ)
    (hf : ∀ h ∈ realGamma0 N, ∀ z, f (h • z) = f z)
    (h : effectiveGamma0 (N * p)) (z : UpperHalfPlane) :
    dilationFunction hp f (h • z) = dilationFunction hp f z := by
  obtain ⟨γ, rfl⟩ := gammaEffectiveProjection_surjective (N * p) h
  rw [gammaEffectiveProjection_smul]
  have hm := (dilation_conjugate_mem_iff hp γ.val).mpr γ.property
  have hh := hf _ hm (widthDilation hp • z)
  simpa only [dilationFunction, mul_smul, inv_smul_smul, realEmbedding_smul] using hh

/-- The actual identity-cover trace of the actual dilation pullback is the standard prime sum. -/
theorem relativeTrace_dilationFunction_eq_primeFunction {N p : ℕ}
    (hN : 0 < N) (hp : p.Prime) (hpN : p.Coprime N) (f : UpperHalfPlane → ℂ)
    (hf : ∀ h ∈ realGamma0 N, ∀ z, f (h • z) = f z) :
    relativeTrace N (N * p) (dilationFunction hp.pos f) = primeFunction hp.pos f := by
  funext z
  calc
    _ = ∑' q : LevelIndex N p,
        dilationFunction hp.pos f (((levelIndexEquiv N p q).out : effectiveModular)⁻¹ • z) :=
      ((levelIndexEquiv N p).tsum_eq (fun q : EffectiveLevelIndex N (N * p) =>
        dilationFunction hp.pos f ((q.out : effectiveModular)⁻¹ • z))).symm
    _ = ∑' q : LevelIndex N p, f (dilationRep hp.pos q • z) := by
      apply tsum_congr
      intro q
      rw [integer_trace_term _ (dilationFunction_invariant hp.pos f hf) q z]
      simp only [dilationFunction, dilationRep, mul_smul, realEmbedding_smul]
    _ = _ := dilation_tsum_eq_prime_sum hN hp hpN f hf z

end

end Erdos287.TauCetiPort.Hecke
