import Erdos287.ClassicalDI.Dispersion.GammaFactored.TypeIIActivity
import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.WFGeometry

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  SieveModel.markedCoefficients actualDensityLabels retainedAuxiliaryRoots

structure WFBoxGeometry (N x ν : ℝ) (auxBlock mainBlock c : ℕ) (V : ℝ) : Prop where
  region : Payment.TypeIIRegion (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock) ν (wfRho x mainBlock c)
  short_power : wfShortScale c ≤ x ^ (ν - τ)
  short_ge_eight : 8 ≤ wfShortScale c
  short_separation : wfShortScale c ≤ V * N ^ (-(1 / 20000000000 : ℝ))
  eight_short_le : 8 * wfShortScale c ≤ V

theorem eight_short_le_of_separation {N S V : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hS : 0 ≤ S)
    (hsep : S ≤ V * N ^ (-(1 / 20000000000 : ℝ))) : 8 * S ≤ V := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have h8 : (8 : ℝ) ≤ N ^ (1 / 20000000000 : ℝ) :=
    ((by norm_num : (8 : ℝ) ≤ 100).trans (hundred_le_omega_power hN)).trans
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hdiv : S ≤ V / N ^ (1 / 20000000000 : ℝ) := by
    simpa only [Real.rpow_neg hN0.le, div_eq_mul_inv] using hsep
  have hp := (le_div_iff₀ (Real.rpow_pos_of_pos hN0 (1 / 20000000000 : ℝ))).mp hdiv
  have hh := (mul_le_mul_of_nonneg_left h8 hS).trans hp
  simpa only [mul_comm] using hh

theorem wfBoxGeometry_of_bounds {N x ν : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (auxBlock mainBlock c : ℕ) (V : ℝ) (hV0 : 0 ≤ V)
    (hblock : Block (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock))
    (hν0 : 1 - 3 * σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock) - Payment.dyadicSlack ≤ ν)
    (hν1 : ν ≤ 1 / 4 + Payment.dyadicSlack)
    (hV : x ^ ν ≤ 2 * V) (hS : wfShortScale c ≤ x ^ (ν - τ))
    (hR : wfMainScale mainBlock c ≤ 2 * x ^ (b - ν + τ)) :
    WFBoxGeometry N x ν auxBlock mainBlock c V := by
  have hregion := typeII_region_of_wf_bounds (hN.trans hNx) hblock hν0 hν1 mainBlock c rfl hS hR
  have hsep := SharedShort.HB.short_dyad_separation_M0 hN hNx hV0 hV hS
  exact ⟨hregion, hS, (by norm_num : (8 : ℝ) ≤ 100).trans
    (wfShortScale_ge_hundred (hN.trans hNx) mainBlock c rfl hregion), hsep,
    eight_short_le_of_separation hN (wfShortScale_pos c).le hsep⟩

theorem wfBoxGeometry_of_root_activation {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x ν V : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (auxBlock mainBlock c : ℕ) (hV0 : 0 ≤ V)
    (hblock : Block (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock))
    (hν0 : 1 - 3 * σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock) - Payment.dyadicSlack ≤ ν)
    (hν1 : ν ≤ 1 / 4 + Payment.dyadicSlack) (hV : x ^ ν ≤ 2 * V)
    (w : ArithmeticFunction ℂ) (f : SplitData x (ν - τ) w)
    (sg : ℕ) (hsg : sg ∈ Ico (2 ^ c) (2 * 2 ^ c)) (hg : f.short sg ≠ 0)
    {Aux T : Finset ℕ} {sr : ℕ} (hsr : sr ∈ Ico (2 ^ c) (2 * 2 ^ c))
    (i : ActualDensityRoot A e N Aux T sr)
    (hi : SharedShort.actualPairCarrierRootWeight (gammaDyadicPairCarrier e N hN auxBlock mainBlock)
      hN (coprimeWFFactor f.long sr) i ≠ 0) : WFBoxGeometry N x ν auxBlock mainBlock c V := by
  have hS := wfShortScale_le_of_active_g f hsg hg
  have hb := actualCoprimeRootWeight_band hN auxBlock mainBlock c f.long i hi hsr
  have hsupport := actualCoprimeRootWeight_support _ hN f.long i hi
  have hR := wfMainScale_le_of_active_f f hb.1 hsupport.2.2.2
  exact wfBoxGeometry_of_bounds hN hNx auxBlock mainBlock c V hV0 hblock hν0 hν1 hV hS hR

theorem wfBoxGeometry_of_nonzero_row {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x ν V : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (auxBlock mainBlock c : ℕ) (hV0 : 0 ≤ V)
    (hblock : Block (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock))
    (hν0 : 1 - 3 * σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock) - Payment.dyadicSlack ≤ ν)
    (hν1 : ν ≤ 1 / 4 + Payment.dyadicSlack) (hV : x ^ ν ≤ 2 * V)
    (w : ArithmeticFunction ℂ) (f : SplitData x (ν - τ) w)
    (C U T Vcol : Finset ℕ) (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ)
    (hC : C ⊆ Ico (2 ^ c) (2 * 2 ^ c))
    (hrow : SharedShort.actualWFRow A e N hN (gammaDyadicPairCarrier e N hN auxBlock mainBlock)
      f.long f.short C U T Vcol α β ≠ 0) : WFBoxGeometry N x ν auxBlock mainBlock c V := by
  obtain ⟨s, hs, hg, u, hu, ha, i, hi⟩ := actualWFRow_active_root hN _ f.long f.short C U T Vcol α β hrow
  exact wfBoxGeometry_of_root_activation A e hN hNx auxBlock mainBlock c hV0 hblock hν0 hν1 hV
    w f s (hC hs) hg (hC hs) i hi

theorem splitData_long_bound_M0 {N x ν θ ξ : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18)) (hblock : Block θ ξ)
    (hν0 : 1 - 3 * σ θ ξ - Payment.dyadicSlack ≤ ν)
    (hν1 : ν ≤ 1 / 4 + Payment.dyadicSlack)
    (w : ArithmeticFunction ℂ) (f : SplitData x (ν - τ) w) {r : ℕ} (hr : f.long r ≠ 0) :
    (r : ℝ) ≤ N ^ (47 / 100 : ℝ) := by
  apply SharedShort.HB.wf_long_coarse_bound_M0 hN hNx
    (by convert hxN using 1 <;> norm_num [IntervalMean.v]) hblock hν0 hν1
  convert f.long_support r hr using 1
  congr 1
  ring

theorem actualCoprimeRootWeight_long_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x ν : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 * IntervalMean.v)) (auxBlock mainBlock : ℕ)
    (hblock : Block (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock))
    (hν0 : 1 - 3 * σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock) - Payment.dyadicSlack ≤ ν)
    (hν1 : ν ≤ 1 / 4 + Payment.dyadicSlack)
    (w : ArithmeticFunction ℂ) (f : SplitData x (ν - τ) w)
    {Aux T : Finset ℕ} {s : ℕ} (i : ActualDensityRoot A e N Aux T s)
    (hi : SharedShort.actualPairCarrierRootWeight (gammaDyadicPairCarrier e N hN auxBlock mainBlock)
      hN (coprimeWFFactor f.long s) i ≠ 0) : (i.1.val.2 : ℝ) ≤ N ^ (47 / 100 : ℝ) := by
  have hs := (actualCoprimeRootWeight_support _ hN f.long i hi).2.2.2
  have hf := f.long_support i.1.val.2 hs
  apply SharedShort.HB.wf_long_coarse_bound_M0 hN hNx hxN hblock hν0 hν1
  convert hf using 1
  congr 1
  ring

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
