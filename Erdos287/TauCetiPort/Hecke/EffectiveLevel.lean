/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
module

public import Erdos287.TauCetiPort.Hecke.Factorization
public import Erdos287.TauCetiPort.Hecke.Gamma0

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open MaassPoincare

noncomputable section

lemma effective_level_mono {N M : ℕ} (hNM : N ∣ M) :
    effectiveGamma0 M ≤ effectiveGamma0 N :=
  Subgroup.map_mono (SpectralGap.Hecke.gamma0_level_mono hNM)

/-- The finite fibre index for the faithful congruence groups. -/
abbrev EffectiveLevelIndex (N M : ℕ) :=
  effectiveGamma0 N ⧸ (effectiveGamma0 M).subgroupOf (effectiveGamma0 N)

instance effectiveLevelIndex_countable (N M : ℕ) : Countable (EffectiveLevelIndex N M) :=
  Quotient.mk_surjective.countable

instance effectiveLevelIndex_finite (N M : ℕ) [NeZero M] : Finite (EffectiveLevelIndex N M) :=
  inferInstance

/-- An actual bijection `Γ₀(N)/±I ≃ (Γ₀(M)\Γ₀(N)) × (Γ₀(M)/±I)`. -/
def effectiveLevelFactorEquiv {N M : ℕ} (hNM : N ∣ M) :
    (EffectiveLevelIndex N M × effectiveGamma0 M) ≃ effectiveGamma0 N :=
  (Equiv.prodCongr (Equiv.refl _)
    (Subgroup.subgroupOfEquivOfLe (effective_level_mono hNM)).symm.toEquiv).trans
      (leftFactorEquiv ((effectiveGamma0 M).subgroupOf (effectiveGamma0 N)))

@[simp] lemma effectiveLevelFactorEquiv_val {N M : ℕ} (hNM : N ∣ M)
    (q : EffectiveLevelIndex N M) (h : effectiveGamma0 M) :
    (effectiveLevelFactorEquiv hNM (q, h) : effectiveModular) =
      (q.out : effectiveModular) * (h : effectiveModular) := by
  simp [effectiveLevelFactorEquiv]

/-- Regroup the original faithful orbit sum into finitely many level-`M` seed sums. -/
theorem effective_orbit_tsum_eq_sum {N M : ℕ} (hNM : N ∣ M)
    [Fintype (EffectiveLevelIndex N M)] (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane)
    (hF : Summable (fun g : effectiveGamma0 N => F (g • z))) :
    ∑' g : effectiveGamma0 N, F (g • z) =
      ∑ q : EffectiveLevelIndex N M, ∑' h : effectiveGamma0 M,
        F ((q.out : effectiveModular) • (h • z)) := by
  let e := effectiveLevelFactorEquiv hNM
  have hs : Summable (fun p : EffectiveLevelIndex N M × effectiveGamma0 M => F (e p • z)) :=
    hF.comp_injective e.injective
  calc
    _ = ∑' p : EffectiveLevelIndex N M × effectiveGamma0 M, F (e p • z) :=
      (e.tsum_eq (fun g => F (g • z))).symm
    _ = ∑' q : EffectiveLevelIndex N M, ∑' h : effectiveGamma0 M,
        F ((q.out : effectiveModular) • (h • z)) := by
      rw [hs.tsum_prod]
      apply tsum_congr
      intro q
      apply tsum_congr
      intro h
      change F ((effectiveLevelFactorEquiv hNM (q, h) : effectiveModular) • z) = _
      rw [effectiveLevelFactorEquiv_val, mul_smul]
      rfl
    _ = _ := tsum_fintype _

end

end Erdos287.TauCetiPort.Hecke
