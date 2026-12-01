module

public import Erdos287.HolomorphicPoincare.StripIntegrability
public import Erdos287.HolomorphicSieve.CuspTransport
public import Erdos287.MaassPoincare.FundamentalUnfolding

/-! Full Petersson unfolding for the actual native holomorphic Poincaré cusp forms. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare HolomorphicSieve
open scoped ComplexConjugate MatrixGroups ModularForm Pointwise

lemma seed_translate (n : ℕ) (m : ℤ) (z : UpperHalfPlane) :
    seed n ((m : ℝ) +ᵥ z) = seed n z := by
  simp_rw [seed_eq_maass]
  exact MaassPoincare.seed_translate n m _ z

lemma petersson_seed_invariant_infinity {N : ℕ} (w n : ℕ) (f : Forms N (2 * w))
    (h : effectiveInfinity N) (z : UpperHalfPlane) :
    petersson (2 * w : ℕ) (seed n) f (h • z) =
      petersson (2 * w : ℕ) (seed n) f z := by
  obtain ⟨m, hm⟩ := effectiveInfinity_exists_translation h
  rw [hm]
  have hf : f ((m : ℝ) +ᵥ z) = f z := by
    apply SlashInvariantForm.vAdd_apply_of_mem_strictPeriods
    simp only [CongruenceSubgroup.strictPeriods_Gamma0, AddSubgroup.mem_zmultiples_iff]
    exact ⟨m, by simp⟩
  simp only [petersson, seed_translate, hf, vadd_im]

lemma term_eq_slash_representative {N : ℕ} (w n : ℕ) (q : CuspCoset N) :
    term w n q = seed n ∣[((2 * w : ℕ) : ℤ)] (representative q).val := by
  have he : mkCoset (representative q) = q := Quotient.out_eq q
  calc
    _ = term w n (mkCoset (representative q)) := congrArg (term w n) he.symm
    _ = _ := rfl

lemma petersson_term_eq_comp {N : ℕ} (w n : ℕ) (f : Forms N (2 * w))
    (q : CuspCoset N) (z : UpperHalfPlane) :
    petersson (2 * w : ℕ) (term w n q) f z =
      petersson (2 * w : ℕ) (seed n) f (cuspRepresentative q • z) := by
  rw [term_eq_slash_representative, cuspRepresentative_smul]
  have hf : (f : UpperHalfPlane → ℂ) ∣[((2 * w : ℕ) : ℤ)] (representative q).val = f :=
    SlashInvariantForm.slash_action_eqn f _ ⟨(representative q).val, (representative q).property, rfl⟩
  conv_lhs => arg 3; rw [← hf]
  exact petersson_slash_SL _ _ _ _ _

lemma petersson_series_eq_tsum {N : ℕ} (w n : ℕ) (f : Forms N (2 * w))
    (z : UpperHalfPlane) :
    petersson (2 * w : ℕ) (series N w n) f z =
      ∑' q : CuspCoset N, petersson (2 * w : ℕ) (term w n q) f z := by
  simp only [petersson, series, Complex.conj_tsum, ← tsum_mul_right]

/-- Every convergence and integrability input in Petersson unfolding is supplied by the actual
positive-frequency seed and the native cusp form. -/
theorem petersson_cuspForm_unfold {N w n : ℕ} [NeZero N] (hw : 2 ≤ w) (hn : 0 < n)
    (f : Forms N (2 * w)) :
    (∫ z in congruenceDomain N, petersson (2 * w : ℕ) (cuspForm (N := N) hw hn) f z) =
      ∫ z in standardStrip, petersson (2 * w : ℕ) (seed n) f z := by
  let H : UpperHalfPlane → ℂ := petersson (2 * w : ℕ) (seed n) f
  have hperiodic := petersson_seed_invariant_infinity w n f
  have hstrip : IntegrableOn H standardStrip :=
    integrableOn_petersson_seed_standardStrip hw hn f
  have hwhole : IntegrableOn H (unfoldedDomain N) :=
    ((isFundamentalDomain_unfoldedDomain N).integrableOn_iff
      (isFundamentalDomain_standardStrip N) hperiodic).mpr hstrip
  have hpieces (q : CuspCoset N) : MeasurableSet (cuspRepresentative q • congruenceDomain N) :=
    ((isOpen_congruenceDomain N).smul _).measurableSet
  have hterm (q : CuspCoset N) :
      IntegrableOn (petersson (2 * w : ℕ) (term w n q) f) (congruenceDomain N) := by
    have hp : IntegrableOn H (cuspRepresentative q • congruenceDomain N) :=
      hwhole.mono_set (subset_iUnion (fun r => cuspRepresentative r • congruenceDomain N) q)
    have hmp := (measurePreserving_smul (cuspRepresentative q) volume).restrict_image_emb
      (measurableEmbedding_const_smul _) (congruenceDomain N)
    rw [image_smul] at hmp
    have hh := (hmp.integrable_comp_emb (measurableEmbedding_const_smul _)).mpr hp
    have he : petersson (2 * w : ℕ) (term w n q) f = H ∘ (cuspRepresentative q • ·) :=
      funext (petersson_term_eq_comp w n f q)
    rwa [← he] at hh
  have hnorm (q : CuspCoset N) :
      (∫ z in congruenceDomain N, ‖petersson (2 * w : ℕ) (term w n q) f z‖) =
        ∫ z in cuspRepresentative q • congruenceDomain N, ‖H z‖ := by
    simp_rw [petersson_term_eq_comp]
    have hh := (measurePreserving_smul (cuspRepresentative q) volume).setIntegral_image_emb
      (measurableEmbedding_const_smul _) (fun z => ‖H z‖) (congruenceDomain N)
    rw [image_smul] at hh
    exact hh.symm
  have hsum : Summable (fun q : CuspCoset N =>
      ∫ z in congruenceDomain N, ‖petersson (2 * w : ℕ) (term w n q) f z‖) := by
    simp_rw [hnorm]
    exact (hasSum_integral_iUnion hpieces (unfoldedDomain_pieces_disjoint N) hwhole.norm).summable
  change (∫ z in congruenceDomain N, petersson (2 * w : ℕ) (series N w n) f z) = _
  calc
    _ = ∑' q : CuspCoset N,
        ∫ z in congruenceDomain N, petersson (2 * w : ℕ) (term w n q) f z := by
      simp_rw [petersson_series_eq_tsum]
      exact (integral_tsum_of_summable_integral_norm hterm hsum).symm
    _ = ∑' q : CuspCoset N, ∫ z in cuspRepresentative q • congruenceDomain N, H z := by
      apply tsum_congr
      intro q
      simp_rw [petersson_term_eq_comp]
      have hh := (measurePreserving_smul (cuspRepresentative q) volume).setIntegral_image_emb
        (measurableEmbedding_const_smul _) H (congruenceDomain N)
      rw [image_smul] at hh
      exact hh.symm
    _ = ∫ z in unfoldedDomain N, H z :=
      (integral_iUnion hpieces (unfoldedDomain_pieces_disjoint N) hwhole).symm
    _ = _ := (isFundamentalDomain_unfoldedDomain N).setIntegral_eq
      (isFundamentalDomain_standardStrip N) hperiodic

theorem peterssonVector_inner_unfold {N w n : ℕ} [NeZero N] (hw : 2 ≤ w) (hn : 0 < n)
    (f : Forms N (2 * w)) :
    inner ℂ (peterssonVector (cuspForm (N := N) hw hn)) (peterssonVector f) =
      ∫ z in standardStrip, petersson (2 * w : ℕ) (seed n) f z := by
  rw [peterssonVector_inner, petersson_cuspForm_unfold]

end

end Erdos287.HolomorphicPoincare
