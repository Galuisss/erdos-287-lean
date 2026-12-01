module

public import Erdos287.SpectralGap.CongruenceTrace
public import Erdos287.SpectralGap.CuspPacking

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ENNReal

noncomputable section

lemma effectiveGamma0_one : effectiveGamma0 1 = ⊤ := by
  apply top_unique
  intro g hg
  obtain ⟨a, rfl⟩ := effectiveProjection_surjective g
  refine ⟨a, ?_, rfl⟩
  change (a 1 0 : ZMod 1) = 0
  exact Subsingleton.elim _ _

lemma congruenceCoset_one_subsingleton : Subsingleton (CongruenceCoset 1) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with | h x =>
    induction b using Quotient.inductionOn with | h y =>
      apply Quotient.sound
      change (QuotientGroup.rightRel (effectiveGamma0 1)) x y
      apply QuotientGroup.rightRel_apply.mpr
      rw [effectiveGamma0_one]
      trivial

lemma congruenceTrace_one {F : UpperHalfPlane → ℝ≥0∞}
    (hinv : ∀ (g : effectiveModular) z, F (g • z) = F z) (z : UpperHalfPlane) :
    congruenceTrace 1 F z = F z := by
  letI := congruenceCoset_one_subsingleton
  let q : CongruenceCoset 1 := congruenceClass 1
  unfold congruenceTrace
  rw [tsum_eq_single q (fun r hr => False.elim (hr (Subsingleton.elim r q)))]
  exact hinv q.out z

lemma invariant_lintegral_level_one_domain {F : UpperHalfPlane → ℝ≥0∞} (hF : Measurable F)
    (hinv : ∀ (g : effectiveModular) z, F (g • z) = F z) :
    (∫⁻ z in congruenceDomain 1, F z) = ∫⁻ z in ModularGroup.fdo, F z := by
  rw [← lintegral_congruenceTrace F hF]
  apply lintegral_congr
  exact congruenceTrace_one hinv

/-- The original density at every actual modular cusp chart is bounded by its true finite-index
trace to the full modular surface. -/
lemma invariant_value_le_congruenceTrace {N : ℕ} (F : UpperHalfPlane → ℝ≥0∞)
    (hinv : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z)
    (g : effectiveModular) (z : UpperHalfPlane) : F (g • z) ≤ congruenceTrace N F z := by
  let q : CongruenceCoset N := congruenceClass g
  have he : F (g • z) = F (q.out • z) :=
    invariant_value_of_congruenceClass_eq hinv (Quotient.out_eq q).symm z
  rw [he]
  change F (q.out • z) ≤ ∑' q : CongruenceCoset N, F (q.out • z)
  exact ENNReal.le_tsum (f := fun r : CongruenceCoset N => F (r.out • z)) q

/-- Actual cusp packing for every integral modular chart, including cusps outside the
Atkin--Lehner normalizer orbit. -/
theorem modular_chart_lintegral_highStrip_le {N : ℕ}
    (F : UpperHalfPlane → ℝ≥0∞) (hF : Measurable F)
    (hinv : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z)
    (g : effectiveModular) {b : ℝ} (hb : 0 < b) :
    (∫⁻ z in highStrip b, F (g • z)) ≤ ENNReal.ofReal (1 + Real.pi / b) *
      ∫⁻ z in congruenceDomain N, F z := by
  have htrace := congruenceTrace_measurable (N := N) hF
  have hfull := congruenceTrace_invariant F hinv
  calc
    _ ≤ ∫⁻ z in highStrip b, congruenceTrace N F z :=
      lintegral_mono (fun z => invariant_value_le_congruenceTrace F hinv g z)
    _ ≤ ENNReal.ofReal (1 + Real.pi / b) * ∫⁻ z in congruenceDomain 1, congruenceTrace N F z := by
      simpa only [Nat.cast_one, one_mul] using invariant_lintegral_highStrip_le (N := 1) (by norm_num)
        (congruenceTrace N F) htrace (fun h z => hfull h.val z) hb
    _ = ENNReal.ofReal (1 + Real.pi / b) * ∫⁻ z in ModularGroup.fdo, congruenceTrace N F z :=
      congrArg (ENNReal.ofReal (1 + Real.pi / b) * ·) (invariant_lintegral_level_one_domain htrace hfull)
    _ = _ := by rw [lintegral_congruenceTrace F hF]

end

end Erdos287.SpectralGap
