/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
module

public import Erdos287.TauCetiPort.Hecke.LevelIndexEquiv
public import Erdos287.TauCetiPort.Hecke.Pairing

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open MeasureTheory MaassPoincare SpectralGap
open scoped MatrixGroups ComplexConjugate

noncomputable section

lemma inverse_value_eq_of_class_eq {N M : ℕ} (F : UpperHalfPlane → ℂ)
    (hinv : ∀ (h : effectiveGamma0 M) z, F (h • z) = F z)
    {a b : effectiveGamma0 N}
    (he : (QuotientGroup.mk a : EffectiveLevelIndex N M) = QuotientGroup.mk b)
    (z : UpperHalfPlane) :
    F ((a : effectiveModular)⁻¹ • z) = F ((b : effectiveModular)⁻¹ • z) := by
  have hi : a⁻¹ * b ∈ (effectiveGamma0 M).subgroupOf (effectiveGamma0 N) := QuotientGroup.eq.mp he
  have hh := hinv ⟨(a⁻¹ * b : effectiveGamma0 N).val, hi⟩ ((b : effectiveModular)⁻¹ • z)
  simpa only [Subgroup.mk_smul, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul,
    smul_inv_smul] using hh

lemma integer_trace_term {N p : ℕ} (F : UpperHalfPlane → ℂ)
    (hinv : ∀ (h : effectiveGamma0 (N * p)) z, F (h • z) = F z)
    (q : LevelIndex N p) (z : UpperHalfPlane) :
    F ((((levelIndexEquiv N p q).out : effectiveGamma0 N) : effectiveModular)⁻¹ • z) =
      F ((q.out : SL(2, ℤ))⁻¹ • z) := by
  have he : (QuotientGroup.mk (gammaEffectiveProjection N q.out) :
      EffectiveLevelIndex N (N * p)) = QuotientGroup.mk (levelIndexEquiv N p q).out := by
    calc
      _ = levelIndexEquiv N p (QuotientGroup.mk q.out) := (levelIndexEquiv_mk N p q.out).symm
      _ = levelIndexEquiv N p q := congrArg _ (Quotient.out_eq q)
      _ = _ := (Quotient.out_eq _).symm
  calc
    _ = F (((gammaEffectiveProjection N q.out)⁻¹ : effectiveGamma0 N) • z) :=
      (inverse_value_eq_of_class_eq F hinv he z).symm
    _ = _ := congrArg F (by
      rw [← map_inv]
      exact gammaEffectiveProjection_smul q.out⁻¹ z)

/-- The native pairing is the sum over the actual determinant-one real double-coset family. -/
theorem heckeCorrespondence_pairing_realRep {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u v : Lp ℂ 2 (quotientArea N)) :
    inner ℂ u (SpectralGap.Hecke.heckeCorrespondence hN hp v) =
      (Real.sqrt (p : ℝ) : ℂ)⁻¹ *
        ∑' q : LevelIndex N p,
          ∫ z in congruenceDomain N,
            surfaceL2Lift v (dilationRep hp q • z) * conj (surfaceL2Lift u z) := by
  let F : UpperHalfPlane → ℂ := fun z => surfaceL2Lift v (widthDilation hp • z)
  have hinv (h : effectiveGamma0 (N * p)) (z : UpperHalfPlane) : F (h • z) = F z := by
    change surfaceL2MeasurableRep v
        (SpectralGap.Hecke.dilationCover hp (surfaceProjection (N * p) (h • z))) =
      surfaceL2MeasurableRep v (SpectralGap.Hecke.dilationCover hp (surfaceProjection (N * p) z))
    rw [surfaceProjection_smul]
  rw [heckeCorrespondence_pairing_sum hN hp]
  congr 1
  calc
    _ = ∑' q : LevelIndex N p,
        ∫ z in congruenceDomain N,
          F (((levelIndexEquiv N p q).out : effectiveModular)⁻¹ • z) *
            conj (surfaceL2Lift u z) :=
      ((levelIndexEquiv N p).tsum_eq (fun q : EffectiveLevelIndex N (N * p) =>
        ∫ z in congruenceDomain N, F ((q.out : effectiveModular)⁻¹ • z) *
          conj (surfaceL2Lift u z))).symm
    _ = _ := by
      apply tsum_congr
      intro q
      apply integral_congr_ae
      filter_upwards [] with z
      rw [integer_trace_term F hinv q z]
      simp only [F, dilationRep, mul_smul, CuspNormalizer.realEmbedding_smul]

end

end Erdos287.TauCetiPort.Hecke
