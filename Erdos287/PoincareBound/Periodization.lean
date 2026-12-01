module

public import Erdos287.MaassPoincare.FundamentalUnfolding
public import Erdos287.MaassPoincare.Multiplicity

/-! The actual cusp periodization map and its geometric squared-norm bound. -/

@[expose] public section

namespace Erdos287.PoincareBound

noncomputable section

open MeasureTheory Set Finset MaassPoincare
open scoped Pointwise ENNReal
open scoped Classical

def periodization (N : ℕ) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  ∑' q : CuspCoset N, F (cuspRepresentative q • z)

theorem representative_height {N : ℕ} (q : CuspCoset N) (z : UpperHalfPlane) :
    (cuspRepresentative q • z).im = height q z := by
  have he : mkCoset (representative q) = q := Quotient.out_eq q
  calc
    _ = ((representative q).val • z).im := by rw [cuspRepresentative_smul]
    _ = height (mkCoset (representative q)) z := (height_mk _ z).symm
    _ = _ := congrArg (fun r => height r z) he

theorem lintegral_periodization {N : ℕ} (F : UpperHalfPlane → ℝ≥0∞) (hF : Measurable F)
    (hperiodic : ∀ (g : effectiveInfinity N) z, F (g • z) = F z) :
    (∫⁻ z in congruenceDomain N, ∑' q : CuspCoset N, F (cuspRepresentative q • z)) =
      ∫⁻ z in standardStrip, F z := by
  have hmeas (q : CuspCoset N) : AEMeasurable (fun z => F (cuspRepresentative q • z))
      (volume.restrict (congruenceDomain N)) :=
    (hF.comp (measurable_const_smul (cuspRepresentative q))).aemeasurable
  rw [lintegral_tsum hmeas]
  calc
    _ = ∑' q : CuspCoset N, ∫⁻ z in cuspRepresentative q • congruenceDomain N, F z := by
      apply tsum_congr
      intro q
      have h := (measurePreserving_smul (cuspRepresentative q) volume).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) F (congruenceDomain N)
      rwa [Set.image_smul] at h
    _ = ∫⁻ z in unfoldedDomain N, F z := by
      exact (lintegral_iUnion (fun q => ((isOpen_congruenceDomain N).smul (cuspRepresentative q)).measurableSet)
        (unfoldedDomain_pieces_disjoint N) F).symm
    _ = _ := (isFundamentalDomain_unfoldedDomain N).setLIntegral_eq
      (isFundamentalDomain_standardStrip N) F hperiodic

theorem periodization_norm_sq_le {N : ℕ} (hN : 0 < N) (F : UpperHalfPlane → ℂ)
    {b : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im) (z : UpperHalfPlane) :
    ENNReal.ofReal (‖periodization N F z‖ ^ 2) ≤
      ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ∑' q : CuspCoset N, ENNReal.ofReal (‖F (cuspRepresentative q • z)‖ ^ 2) := by
  let hs := finite_height_ge hN z hb
  let s := hs.toFinset
  have hz : ∀ q ∉ s, F (cuspRepresentative q • z) = 0 := by
    intro q hq
    by_contra hne
    apply hq
    apply hs.mem_toFinset.mpr
    change b ≤ height q z
    rw [← representative_height]
    exact hcut _ hne
  have hsum : periodization N F z = ∑ q ∈ s, F (cuspRepresentative q • z) := tsum_eq_sum hz
  have hsquares : (∑' q : CuspCoset N, ENNReal.ofReal (‖F (cuspRepresentative q • z)‖ ^ 2)) =
      ∑ q ∈ s, ENNReal.ofReal (‖F (cuspRepresentative q • z)‖ ^ 2) := by
    apply tsum_eq_sum
    intro q hq
    simp only [hz q hq, norm_zero, zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero]
  have hcard : (s.card : ℝ) ≤ 1 + Real.pi / ((N : ℝ) * b) := by
    simpa only [s, ← Set.ncard_eq_toFinset_card _ hs] using ncard_height_ge_le hN z hb
  have hreal : ‖periodization N F z‖ ^ 2 ≤
      (s.card : ℝ) * ∑ q ∈ s, ‖F (cuspRepresentative q • z)‖ ^ 2 := by
    rw [hsum]
    calc
      _ ≤ (∑ q ∈ s, ‖F (cuspRepresentative q • z)‖) ^ 2 := by
        have hn := norm_sum_le s (fun q => F (cuspRepresentative q • z))
        have hnonneg : 0 ≤ ∑ q ∈ s, ‖F (cuspRepresentative q • z)‖ :=
          sum_nonneg (fun q _ => norm_nonneg (F (cuspRepresentative q • z)))
        nlinarith [norm_nonneg (∑ q ∈ s, F (cuspRepresentative q • z))]
      _ ≤ _ := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
          (fun q => ‖F (cuspRepresentative q • z)‖)
  rw [hsquares]
  calc
    _ ≤ ENNReal.ofReal ((s.card : ℝ) * ∑ q ∈ s, ‖F (cuspRepresentative q • z)‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (s.card : ℝ) * ∑ q ∈ s,
        ENNReal.ofReal (‖F (cuspRepresentative q • z)‖ ^ 2) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_sum_of_nonneg (fun q hq => sq_nonneg _)]
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hcard) le_rfl

theorem periodization_lintegral_sq_le {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : Measurable F) (hperiodic : ∀ (g : effectiveInfinity N) z, F (g • z) = F z)
    {b : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im) :
    (∫⁻ z in congruenceDomain N, ENNReal.ofReal (‖periodization N F z‖ ^ 2)) ≤
      ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ∫⁻ z in standardStrip, ENNReal.ofReal (‖F z‖ ^ 2) := by
  calc
    _ ≤ ∫⁻ z in congruenceDomain N, ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ∑' q : CuspCoset N, ENNReal.ofReal (‖F (cuspRepresentative q • z)‖ ^ 2) :=
      lintegral_mono (periodization_norm_sq_le hN F hb hcut)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [lintegral_periodization _ ((hF.norm.pow_const 2).ennreal_ofReal)]
      intro g z
      rw [hperiodic]

end

end Erdos287.PoincareBound
