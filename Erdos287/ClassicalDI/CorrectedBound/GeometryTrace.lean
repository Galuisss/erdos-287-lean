import Erdos287.ClassicalDI.CorrectedBound.SelbergInput
import Erdos287.DIAverage.SameSignGeometry.Trace
import Erdos287.DIAverage.SubfamilyOpposite

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  BesselTransform DIBilinear DIAverage DoubleHeight
open scoped ComplexConjugate Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem sameSign_coprime_trace {U V D Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (I J : Finset ℕ) (a : ℕ → ℂ) (b : coprimeDyadicPairs U V → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y) :
    Tendsto (fun j : ℕ =>
      sameSignHolomorphicFamily hU hV (coprimeDyadicPairs U V) coprimeNormalizer
        D I J a b g -
      mixedFamily D (j : ℝ) (natCarrier I) (natCarrier J) (natCoefficient a)
        (fun q => natCoefficient (b q)) (natCarrier_nonzero I hm) (natCarrier_nonzero J hn)
        g hY true) atTop
      (𝓝 (sameSignSubfamilyGeometry hU hV (coprimeDyadicPairs U V) D I J a b hm hn
        g (zero_lt_one.trans_le hY))) := by
  have ht (q : coprimeDyadicPairs U V) :
      Tendsto (fun j : ℕ =>
        sameSignHolomorphicTerm hU hV (coprimeDyadicPairs U V) coprimeNormalizer I J a b g q -
        CorrectedBound.mixedBandPairing (coprimeNormalizer q)
          (coprimePair_left_pos q) (coprimePair_right_pos q) (j : ℝ) (g q) hY
          (natCarrier I) (natCarrier J) (natCoefficient a) (natCoefficient (b q))
          (natCarrier_nonzero I hm) (natCarrier_nonzero J hn) true) atTop
        (𝓝 (sameSignSubfamilyPhysicalTerm hU hV (coprimeDyadicPairs U V) I J a b
          hm hn g (zero_lt_one.trans_le hY) q)) := by
    let : NeZero (q.val.val.1 * q.val.val.2) :=
      ⟨(Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)).ne'⟩
    have hu := dyadicPairWindow_left_gt_one hU hV.le q.val
    have hh := CorrectedBound.native_sameSign_mixed_columns_trace (coprimeNormalizer q)
      hu (coprimePair_right_pos q) I J (fun n => conj (a n)) (b q) hm hn (g q) hY
    simp_rw [natBandColumn_eq _ _ I (fun n => conj (a n)) hm,
      natBandColumn_eq _ _ J (b q) hn, natCoefficient_conj] at hh
    simpa only [sameSignHolomorphicTerm, CorrectedBound.mixedBandPairing, bandProfile,
      ite_true, sameSignSubfamilyPhysicalTerm] using hh
  have hs : Tendsto (fun j : ℕ => ∑ q : coprimeDyadicPairs U V,
      ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
        (sameSignHolomorphicTerm hU hV (coprimeDyadicPairs U V) coprimeNormalizer I J a b g q -
          CorrectedBound.mixedBandPairing (coprimeNormalizer q)
            (coprimePair_left_pos q) (coprimePair_right_pos q) (j : ℝ) (g q) hY
            (natCarrier I) (natCarrier J) (natCoefficient a) (natCoefficient (b q))
            (natCarrier_nonzero I hm) (natCarrier_nonzero J hn) true)) atTop
      (𝓝 (sameSignSubfamilyGeometry hU hV (coprimeDyadicPairs U V) D I J a b hm hn
        g (zero_lt_one.trans_le hY))) := by
    apply tendsto_finsetSum
    intro q _
    exact (ht q).const_mul _
  simpa only [mul_sub, Finset.sum_sub_distrib, sameSignHolomorphicFamily, mixedFamily] using hs

theorem opposite_coprime_trace {U V D Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y) :
    Tendsto (fun j : ℕ =>
      mixedFamily D (j : ℝ) I J a b (fun m hmI => ne_of_lt (hm m hmI))
        (fun n hnJ => ne_of_gt (hn n hnJ)) g hY false) atTop
      (𝓝 (∑ q : coprimeDyadicPairs U V,
        ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
        subfamilyOppositeGeometry hU hV (coprimeDyadicPairs U V) I J a b hm hn
          g (zero_lt_one.trans_le hY) q)) := by
  unfold mixedFamily
  apply tendsto_finsetSum
  intro q _
  have hu := dyadicPairWindow_left_gt_one hU hV.le q.val
  have hh := native_opposite_mixed_bilinear_trace (coprimeNormalizer q) hu
    (coprimePair_right_pos q) I J (fun n => conj (a n)) (b q) hm hn (g q)
      (zero_lt_one.trans_le hY)
  have hht := hh.const_mul (Complex.ofReal (D * Real.sqrt (q.val.val.1 : ℝ)))
  simpa only [CorrectedBound.mixedBandPairing, bandProfile, Bool.false_eq_true,
    ite_false, subfamilyOppositeGeometry] using hht

end

end Erdos287.ClassicalDI.CorrectedBound
