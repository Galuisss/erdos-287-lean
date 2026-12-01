module

public import Erdos287.MaassPoincare.StandardStrip
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set

/-- The actual closed coordinate rectangle inside the upper half-plane. -/
def heightBox (b B : ℝ) : Set UpperHalfPlane :=
  {z | z.re ∈ Icc 0 1 ∧ z.im ∈ Icc b B}

lemma isCompact_heightBox {b : ℝ} (hb : 0 < b) (B : ℝ) : IsCompact (heightBox b B) := by
  have he : ((↑) : UpperHalfPlane → ℂ) '' heightBox b B = (Icc (0 : ℝ) 1) ×ℂ (Icc b B) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      change z.re ∈ Icc 0 1 ∧ z.im ∈ Icc b B at hz
      exact ⟨⟨z, hb.trans_le hz.2.1⟩, hz, rfl⟩
  apply UpperHalfPlane.isEmbedding_coe.isCompact_iff.mpr
  rw [he]
  exact isCompact_Icc.reProdIm isCompact_Icc

/-- A compact positive-height seed times any continuous function is integrable over the true standard
strip. All its nonzero values lie in an explicit compact coordinate rectangle. -/
lemma integrableOn_seed_mul_standardStrip (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    {F : UpperHalfPlane → ℂ} (hF : Continuous F) :
    IntegrableOn (fun z => seed n φ z * F z) standardStrip := by
  have hbox : IntegrableOn (fun z => seed n φ z * F z) (heightBox b B) :=
    ((seed_continuous n hφ).mul hF).continuousOn.integrableOn_compact
    (isCompact_heightBox hb B)
  apply hbox.of_forall_sdiff_eq_zero measurableSet_standardStrip
  intro z hz
  have hzero : φ z.im = 0 := by
    by_contra hne
    have hh := hcut z.im hne
    exact hz.2 ⟨⟨hz.1.1, hz.1.2.le⟩, hh⟩
  simp only [seed, hzero, zero_mul]

lemma invariant_effective_of_gamma {N : ℕ} {F : UpperHalfPlane → ℂ}
    (hF : ∀ (g : CongruenceSubgroup.Gamma0 N) z, F (g.val • z) = F z) :
    ∀ (h : effectiveGamma0 N) z, F (h • z) = F z := by
  intro h z
  obtain ⟨g, rfl⟩ := gammaEffectiveProjection_surjective N h
  rw [gammaEffectiveProjection_smul]
  exact hF g z

lemma invariant_gamma_of_effective {N : ℕ} {F : UpperHalfPlane → ℂ}
    (hF : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z) :
    ∀ (g : CongruenceSubgroup.Gamma0 N) z, F (g.val • z) = F z := by
  intro g z
  simpa only [gammaEffectiveProjection_smul] using hF (gammaEffectiveProjection N g) z

lemma seed_mul_invariant_infinity {N : ℕ} (n : ℤ) (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ)
    (hF : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z) :
    ∀ (h : effectiveInfinity N) z, seed n φ (h • z) * F (h • z) = seed n φ z * F z := by
  intro h z
  obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation h
  have hs : seed n φ (h • z) = seed n φ z := by rw [hk, seed_translate]
  rw [hs]
  exact congrArg (fun a : ℂ => seed n φ z * a) (hF h.val z)

end Erdos287.MaassPoincare
