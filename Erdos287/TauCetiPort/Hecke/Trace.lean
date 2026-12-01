/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
module

public import Erdos287.TauCetiPort.Hecke.EffectiveLevel
public import Erdos287.MaassPoincare.SurfaceL2Lift
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open MeasureTheory Set MaassPoincare
open scoped Pointwise ENNReal

noncomputable section

/-- The actual finite-cover trace, using inverse left-coset representatives. -/
def relativeTrace (N M : ℕ) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  ∑' q : EffectiveLevelIndex N M, F ((q.out : effectiveModular)⁻¹ • z)

theorem relativeTrace_invariant {N M : ℕ} (F : UpperHalfPlane → ℂ)
    (hinv : ∀ (h : effectiveGamma0 M) z, F (h • z) = F z)
    (g : effectiveGamma0 N) (z : UpperHalfPlane) :
    relativeTrace N M F (g • z) = relativeTrace N M F z := by
  have hterm (q : EffectiveLevelIndex N M) :
      F ((q.out : effectiveModular)⁻¹ • (g • z)) =
        F (((g⁻¹ • q).out : effectiveModular)⁻¹ • z) := by
    have he : (QuotientGroup.mk (g⁻¹ * q.out) : EffectiveLevelIndex N M) =
        QuotientGroup.mk (g⁻¹ • q).out := by
      calc
        _ = g⁻¹ • (QuotientGroup.mk q.out : EffectiveLevelIndex N M) := rfl
        _ = g⁻¹ • q := congrArg (fun r : EffectiveLevelIndex N M => g⁻¹ • r) (Quotient.out_eq q)
        _ = _ := (Quotient.out_eq _).symm
    have hi : (g⁻¹ * q.out)⁻¹ * (g⁻¹ • q).out ∈
        (effectiveGamma0 M).subgroupOf (effectiveGamma0 N) := QuotientGroup.eq.mp he
    have hh := hinv ⟨((g⁻¹ * q.out)⁻¹ * (g⁻¹ • q).out : effectiveGamma0 N).val, hi⟩
      (((g⁻¹ • q).out : effectiveModular)⁻¹ • z)
    change F ((q.out : effectiveModular)⁻¹ • ((g : effectiveModular) • z)) = _
    simpa only [Subgroup.mk_smul, Subgroup.coe_mul, Subgroup.coe_inv,
      mul_inv_rev, inv_inv, mul_smul, smul_inv_smul] using hh
  unfold relativeTrace
  simp_rw [hterm]
  exact (MulAction.toPerm g⁻¹).tsum_eq (fun q : EffectiveLevelIndex N M =>
    F ((q.out : effectiveModular)⁻¹ • z))

/-- A level-`M` domain made from the actual level-`N` domain. -/
def relativeDomain (N M : ℕ) : Set UpperHalfPlane :=
  ⋃ q : EffectiveLevelIndex N M, (q.out : effectiveModular)⁻¹ • congruenceDomain N

lemma relativeDomain_cells_pairwise (N M : ℕ) :
    Pairwise (fun q r : EffectiveLevelIndex N M => Disjoint
      ((q.out : effectiveModular)⁻¹ • congruenceDomain N)
      ((r.out : effectiveModular)⁻¹ • congruenceDomain N)) := by
  intro q r hqr
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  dsimp only at he
  have ha : ((r.out * q.out⁻¹ : effectiveGamma0 N)) • x = y := by
    change ((r.out : effectiveModular) * (q.out : effectiveModular)⁻¹) • x = y
    rw [mul_smul]
    rw [← he, smul_inv_smul]
  have hg := congruenceDomain_unique (r.out * q.out⁻¹) x hx (by rw [ha]; exact hy)
  have hout : q.out = r.out := by
    have hh := congrArg (fun a : effectiveGamma0 N => a * q.out) hg
    simpa using hh.symm
  apply hqr
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' r, hout]

lemma relativeDomain_unique {N M : ℕ} (hNM : N ∣ M) (h : effectiveGamma0 M)
    (z : UpperHalfPlane) (hz : z ∈ relativeDomain N M)
    (hhz : h • z ∈ relativeDomain N M) : h = 1 := by
  obtain ⟨q, x, hx, rfl⟩ := Set.mem_iUnion.mp hz
  obtain ⟨r, y, hy, he⟩ := Set.mem_iUnion.mp hhz
  change (r.out : effectiveModular)⁻¹ • y =
    (h : effectiveModular) • ((q.out : effectiveModular)⁻¹ • x) at he
  let hN : effectiveGamma0 N := ⟨h.val, effective_level_mono hNM h.property⟩
  have ha : (r.out * hN * q.out⁻¹) • x = y := by
    change ((r.out : effectiveModular) * (h : effectiveModular) *
      (q.out : effectiveModular)⁻¹) • x = y
    rw [mul_smul, mul_smul]
    rw [← he, smul_inv_smul]
  have hg := congruenceDomain_unique (r.out * hN * q.out⁻¹) x hx (by rw [ha]; exact hy)
  have hq : q.out = r.out * hN := by
    have hh := congrArg (fun a : effectiveGamma0 N => a * q.out) hg
    simpa using hh.symm
  have hqr : q = r := by
    rw [← QuotientGroup.out_eq' q, hq,
      QuotientGroup.mk_mul_of_mem _ (show hN ∈
        (effectiveGamma0 M).subgroupOf (effectiveGamma0 N) from h.property), QuotientGroup.out_eq']
  subst r
  have hhN : hN = 1 := by
    have heq : q.out * hN = q.out * 1 := by simpa using hq.symm
    exact mul_left_cancel heq
  exact Subtype.ext (congrArg (fun g : effectiveGamma0 N => g.val) hhN)

theorem relativeDomain_isFundamentalDomain {N M : ℕ} (hNM : N ∣ M) :
    IsFundamentalDomain (effectiveGamma0 M) (relativeDomain N M) volume := by
  change IsFundamentalDomain (effectiveGamma0 M)
    (⋃ q : EffectiveLevelIndex N M, (q.out : effectiveModular)⁻¹ • congruenceDomain N) volume
  apply IsFundamentalDomain.mk''
    (isOpen_iUnion (fun q : EffectiveLevelIndex N M => (isOpen_congruenceDomain N).smul
      ((q.out : effectiveModular)⁻¹))).measurableSet.nullMeasurableSet
  · filter_upwards [congruenceDomain_ae_covers N] with z hz
    obtain ⟨g, hg⟩ := hz
    let q : EffectiveLevelIndex N M := QuotientGroup.mk g
    have hi : q.out⁻¹ * g ∈ (effectiveGamma0 M).subgroupOf (effectiveGamma0 N) :=
      QuotientGroup.eq.mp (Quotient.out_eq q)
    let h : effectiveGamma0 M := ⟨(q.out⁻¹ * g : effectiveGamma0 N).val, hi⟩
    refine ⟨h, Set.mem_iUnion.mpr ⟨q, g • z, hg, ?_⟩⟩
    change (q.out : effectiveModular)⁻¹ • ((g : effectiveModular) • z) =
      ((q.out : effectiveModular)⁻¹ * (g : effectiveModular)) • z
    exact (mul_smul _ _ _).symm
  · intro h hh
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    rintro z ⟨w, hw, rfl⟩ hz
    exact hh (relativeDomain_unique hNM h w hw hz)
  · intro h
    exact (measurePreserving_smul h volume).quasiMeasurePreserving

lemma lintegral_relativeDomain (N M : ℕ)
    (F : UpperHalfPlane → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z in congruenceDomain N,
      ∑' q : EffectiveLevelIndex N M, F ((q.out : effectiveModular)⁻¹ • z)) =
      ∫⁻ z in relativeDomain N M, F z := by
  have hm (q : EffectiveLevelIndex N M) :
      AEMeasurable (fun z : UpperHalfPlane => F ((q.out : effectiveModular)⁻¹ • z))
        (volume.restrict (congruenceDomain N)) :=
    (hF.comp (measurable_const_smul ((q.out : effectiveModular)⁻¹))).aemeasurable
  rw [lintegral_tsum hm]
  calc
    _ = ∑' q : EffectiveLevelIndex N M,
        ∫⁻ z in (q.out : effectiveModular)⁻¹ • congruenceDomain N, F z := by
      apply tsum_congr
      intro q
      have hh := (effective_measurePreserving ((q.out : effectiveModular)⁻¹)).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) F (congruenceDomain N)
      rwa [Set.image_smul] at hh
    _ = ∫⁻ z in relativeDomain N M, F z :=
      (lintegral_iUnion (fun q : EffectiveLevelIndex N M => ((isOpen_congruenceDomain N).smul
        ((q.out : effectiveModular)⁻¹)).measurableSet)
        (relativeDomain_cells_pairwise N M) F).symm

/-- Exact relative trace formula for every measurable invariant nonnegative density. -/
theorem lintegral_relative_trace {N M : ℕ} (hNM : N ∣ M)
    (F : UpperHalfPlane → ℝ≥0∞) (hF : Measurable F)
    (hinv : ∀ (h : effectiveGamma0 M) z, F (h • z) = F z) :
    (∫⁻ z in congruenceDomain N,
      ∑' q : EffectiveLevelIndex N M, F ((q.out : effectiveModular)⁻¹ • z)) =
      ∫⁻ z in congruenceDomain M, F z := by
  rw [lintegral_relativeDomain N M F hF]
  exact (relativeDomain_isFundamentalDomain hNM).setLIntegral_eq
    (isFundamentalDomain_congruenceDomain M) F hinv

/-- Exact relative trace for an integrable complex density on the original surfaces. -/
theorem integral_relative_trace {N M : ℕ} (hNM : N ∣ M)
    [Fintype (EffectiveLevelIndex N M)] (F : UpperHalfPlane → ℂ)
    (hF : IntegrableOn F (congruenceDomain M))
    (hinv : ∀ (h : effectiveGamma0 M) z, F (h • z) = F z) :
    (∫ z in congruenceDomain M, F z) =
      ∑ q : EffectiveLevelIndex N M,
        ∫ z in congruenceDomain N, F ((q.out : effectiveModular)⁻¹ • z) := by
  have hrel : IntegrableOn F (relativeDomain N M) :=
    ((relativeDomain_isFundamentalDomain hNM).integrableOn_iff
      (isFundamentalDomain_congruenceDomain M) hinv).mpr hF
  calc
    _ = ∫ z in relativeDomain N M, F z :=
      (isFundamentalDomain_congruenceDomain M).setIntegral_eq
        (relativeDomain_isFundamentalDomain hNM) hinv
    _ = ∑ q : EffectiveLevelIndex N M,
        ∫ z in (q.out : effectiveModular)⁻¹ • congruenceDomain N, F z :=
      integral_iUnion_fintype (fun q => ((isOpen_congruenceDomain N).smul
        ((q.out : effectiveModular)⁻¹)).measurableSet)
        (relativeDomain_cells_pairwise N M)
        (fun q => hrel.mono_set (show (q.out : effectiveModular)⁻¹ • congruenceDomain N ⊆
          ⋃ r : EffectiveLevelIndex N M, (r.out : effectiveModular)⁻¹ • congruenceDomain N from
            Set.subset_iUnion (fun r : EffectiveLevelIndex N M =>
              (r.out : effectiveModular)⁻¹ • congruenceDomain N) q))
    _ = _ := Finset.sum_congr rfl (fun q _ => by
      have hh := (effective_measurePreserving ((q.out : effectiveModular)⁻¹)).setIntegral_image_emb
        (measurableEmbedding_const_smul _) F (congruenceDomain N)
      simpa only [Set.image_smul] using hh)

end

end Erdos287.TauCetiPort.Hecke
