import Erdos287.ClassicalDI.SharedShort.Native.LabelArithmeticInequalities
import Erdos287.ClassicalDI.SharedShort.Deletion.InnerCutoffs
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusBudget

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open PairPrimeMoment Finset
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem shortGcdCutoff_power_M0 {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (k : ℕ) (hk : k ≤ 1000000) :
    Deletion.shortGcdCutoff x ^ k ≤ x ^ IntervalMean.v :=
  sharedShort_small_gcd_cutoff_power_M26 (Threshold.legacy_quarter_le hx) k hk

theorem overlapCutoff_le_shortGcdCutoff {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    overlapCutoff x ≤ Deletion.shortGcdCutoff x := by
  apply Real.exp_le_exp.mpr
  exact Real.rpow_le_rpow_of_exponent_le (Threshold.one_le_log_of_quarter_le hx) (by norm_num)

theorem overlapCutoff_power_M0 {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (k : ℕ) (hk : k ≤ 1000000) :
    overlapCutoff x ^ k ≤ x ^ IntervalMean.v :=
  (pow_le_pow_left₀ (by unfold overlapCutoff; positivity) (overlapCutoff_le_shortGcdCutoff hx) k).trans
    (shortGcdCutoff_power_M0 hx k hk)

/-- The four retained overlap gates produce the actual full-label class bound. -/
theorem retained_label_overlap_small {n : ℕ} {A : IntegerTemplate sieveDimension}
    {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x : ℝ} {Aux WF : Finset ℕ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) {m k : ℕ}
    (h : typeIISharedTTRetainedMask (overlapCutoff x) (Deletion.shortGcdCutoff x) l.val z.val m k) :
    (Native.actualSharedLabelOverlap l z : ℝ) ≤ x ^ IntervalMean.v := by
  have hh := Native.actualSharedLabelOverlap_four_bound l z
    (show 0 ≤ overlapCutoff x by unfold overlapCutoff; positivity)
    h.1 h.2.2.2.2.1 h.2.2.2.2.2 h.2.2.2.1
  exact hh.trans (overlapCutoff_power_M0 hx 4 (by norm_num))

theorem retained_dilation_small {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    {m k dL dR : ℕ} (hd : dL * dR = Nat.gcd m k)
    (h : (Nat.gcd m k : ℝ) ≤ Deletion.shortGcdCutoff x) :
    ((dL * dR : ℕ) : ℝ) ≤ x ^ IntervalMean.v := by
  rw [hd]
  exact h.trans (by simpa only [pow_one] using shortGcdCutoff_power_M0 hx 1 (by norm_num))

end
end Erdos287.ClassicalDI.SharedShort
