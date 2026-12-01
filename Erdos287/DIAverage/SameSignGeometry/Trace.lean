import Erdos287.DIAverage.SameSignGeometry.Holomorphic
import Erdos287.DIAverage.Subfamily
import Erdos287.DIAverage.Constants

/-! The complete native same-sign trace on an actual finite modulus subfamily. -/

namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform DIBilinear
open SpectralProbe.ExchangeBudget
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def sameSignSubfamilyPhysicalTerm {U V Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (S : Finset (dyadicPairWindow U V)) (I J : Finset ℕ) (a : ℕ → ℂ) (b : S → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n) (g : S → LogTest Y) (hY : 0 < Y) (p : S) : ℂ :=
  sameSignMixedGeometry (u := p.val.val.1) (v := p.val.val.2)
    (by have hh := dyadicPairWindow_left_gt_one hU hV.le p.val; omega)
    (dyadicPairWindow_right_pos (zero_lt_one.trans hU).le hV p.val)
    I J (fun n => conj (a n)) (b p) hm hn (g p) hY

def sameSignSubfamilyGeometry {U V Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (S : Finset (dyadicPairWindow U V)) (D : ℝ) (I J : Finset ℕ) (a : ℕ → ℂ) (b : S → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n) (g : S → LogTest Y) (hY : 0 < Y) : ℂ :=
  ∑ p : S, ((D * Real.sqrt (p.val.val.1 : ℝ) : ℝ) : ℂ) *
    sameSignSubfamilyPhysicalTerm hU hV S I J a b hm hn g hY p

def sameSignSubfamilyMaassFamily {U V Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (S : Finset (dyadicPairWindow U V))
    (w : ∀ p : S, CuspNormalizer.Data p.val.val.1 p.val.val.2)
    (D : ℝ) (I J : Finset ℕ) (a : ℕ → ℂ) (b : S → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n) (g : S → LogTest Y) (hY : 1 ≤ Y) (T : ℝ) : ℂ :=
  ∑ p : S, ((D * Real.sqrt (p.val.val.1 : ℝ) : ℝ) : ℂ) *
    subfamilyMixedBandPairing hU hV S w (natCarrier I) (natCarrier J) (natCoefficient a)
      (fun p => natCoefficient (b p)) (natCarrier_nonzero I hm) (natCarrier_nonzero J hn) g hY true T p

theorem native_sameSign_subfamily_trace {U V D Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (S : Finset (dyadicPairWindow U V))
    (w : ∀ p : S, CuspNormalizer.Data p.val.val.1 p.val.val.2)
    (I J : Finset ℕ) (a : ℕ → ℂ) (b : S → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : S → LogTest Y) (hY : 1 ≤ Y)
    (hgapI : ∀ (N : ℕ+) (T : ℝ), 1 / 4 ≤ T →
      SingleExchange.RadialGap N.pos T (natCarrier I) (natCarrier_nonzero I hm))
    (hgapJ : ∀ (p : S) (T : ℝ), 1 / 4 ≤ T →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU hV p.val) T (natCarrier J) (natCarrier_nonzero J hn)) :
    Tendsto (fun j : ℕ => sameSignHolomorphicFamily hU hV S w D I J a b g -
      sameSignSubfamilyMaassFamily hU hV S w D I J a b hm hn g hY (j : ℝ)) atTop
      (𝓝 (sameSignSubfamilyGeometry hU hV S D I J a b hm hn g (zero_lt_one.trans_le hY))) := by
  have ht (p : S) : Tendsto (fun j : ℕ => sameSignHolomorphicTerm hU hV S w I J a b g p -
      subfamilyMixedBandPairing hU hV S w (natCarrier I) (natCarrier J) (natCoefficient a)
        (fun p => natCoefficient (b p)) (natCarrier_nonzero I hm) (natCarrier_nonzero J hn) g hY true (j : ℝ) p)
      atTop (𝓝 (sameSignSubfamilyPhysicalTerm hU hV S I J a b hm hn g (zero_lt_one.trans_le hY) p)) := by
    have hu := dyadicPairWindow_left_gt_one hU hV.le p.val
    have hv := dyadicPairWindow_right_pos (zero_lt_one.trans hU).le hV p.val
    have hu0 : 0 < p.val.val.1 := by omega
    let hN := Nat.mul_pos hu0 hv
    letI : NeZero (p.val.val.1 * p.val.val.2) := ⟨hN.ne'⟩
    have hgI : ∀ T : ℝ, SingleExchange.RadialGap hN T (natCarrier I) (natCarrier_nonzero I hm) :=
      radialGap_all_bands_of_quarter hN (natCarrier I) (natCarrier_nonzero I hm)
        (fun T hT => hgapI (closedPairLevel p.val) T hT)
    have hgJ : ∀ T : ℝ, SingleExchange.RadialGap hN T (natCarrier J) (natCarrier_nonzero J hn) :=
      radialGap_all_bands_of_quarter hN (natCarrier J) (natCarrier_nonzero J hn) (hgapJ p)
    have hs := native_sameSign_mixed_columns_trace (w p) hu hv I J (fun n => conj (a n)) (b p) hm hn (g p) hY hgI hgJ
    simp_rw [natBandColumn_eq hN _ I (fun n => conj (a n)) hm,
      natBandColumn_eq hN _ J (b p) hn, natCoefficient_conj] at hs
    simpa only [sameSignHolomorphicTerm, subfamilyMixedBandPairing, bandFamilyProfile, ite_true,
      sameSignSubfamilyPhysicalTerm] using hs
  have hs : Tendsto (fun j : ℕ => ∑ p : S, ((D * Real.sqrt (p.val.val.1 : ℝ) : ℝ) : ℂ) *
      (sameSignHolomorphicTerm hU hV S w I J a b g p -
        subfamilyMixedBandPairing hU hV S w (natCarrier I) (natCarrier J) (natCoefficient a)
          (fun p => natCoefficient (b p)) (natCarrier_nonzero I hm) (natCarrier_nonzero J hn) g hY true (j : ℝ) p))
      atTop (𝓝 (sameSignSubfamilyGeometry hU hV S D I J a b hm hn g (zero_lt_one.trans_le hY))) := by
    apply tendsto_finsetSum
    intro p hp
    exact (ht p).const_mul _
  simpa only [mul_sub, Finset.sum_sub_distrib, sameSignHolomorphicFamily, sameSignSubfamilyMaassFamily] using hs

theorem sameSignSubfamilyMaassFamily_bound {U V P Q Cgeo D Y d : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hP : 1 ≤ P) (hQ : 0 < Q) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ)) (S : Finset (dyadicPairWindow U V))
    (w : ∀ p : S, CuspNormalizer.Data p.val.val.1 p.val.val.2)
    (I J : Finset ℕ) (a : ℕ → ℂ) (b : S → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : S → LogTest Y) (hY : 1 ≤ Y) (hg : ∀ p, derivativeBudget (g p) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hmPlo : ∀ m ∈ I, P ≤ (m : ℝ)) (hmPhi : ∀ m ∈ I, (m : ℝ) ≤ 2 * P)
    (hnQ : ∀ n ∈ J, (n : ℝ) ≤ 2 * Q) (T : ℝ) (hT : 1 / 4 ≤ T)
    (hgapI : ∀ (N : ℕ+) (R : ℝ), 1 / 4 ≤ R →
      SingleExchange.RadialGap N.pos R (natCarrier I) (natCarrier_nonzero I hm))
    (hgapJ : ∀ p : S, SingleExchange.RadialGap
      (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) p.val) T (natCarrier J) (natCarrier_nonzero J hn))
    {F : ℝ} (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) → ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖sameSignSubfamilyMaassFamily hU (zero_lt_one.trans_le hV) S w D I J a b hm hn g hY T‖ ≤
      averagedScalarBudget U (U * V) Q Y D d F (∑ n ∈ I, ‖a n‖ ^ 2)
        (∑ p : S, ∑ n ∈ J, ‖b p n‖ ^ 2) (averagedLevelGain (U * V) V Cgeo) := by
  have hh := mixed_band_subfamily_averaged_bound hU hV hP hQ hD hd hPL S w
    (natCarrier I) (natCarrier J) (natCoefficient a) (fun p => natCoefficient (b p))
    (natCarrier_nonzero I hm) (natCarrier_nonzero J hn) g hY hg hscale
    (natCarrier_lower_length I hmPlo) (natCarrier_length I hmPhi) (natCarrier_length J hnQ)
    true T hT hgapI hgapJ hF hdiv
  simp only [coefficientMass, natCoefficient_energy] at hh
  simpa only [sameSignSubfamilyMaassFamily, averagedFamilyBudget, averagedDIEnvelope, averagedScalarBudget] using hh

end
end Erdos287.DIAverage
