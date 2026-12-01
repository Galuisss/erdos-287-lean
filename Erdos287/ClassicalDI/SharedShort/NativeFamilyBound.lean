import Erdos287.ClassicalDI.SharedShort.ActiveGeometry
import Erdos287.ClassicalDI.SharedShort.FamilyBound
import Erdos287.ClassicalDI.Payment.Normalization

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment Payment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
set_option maxHeartbeats 900000

def nativePowerLoss : ℝ := 15 * IntervalMean.d + 26 * IntervalMean.v

theorem geometric_rounded_sameB {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (g : SharedShortFrozenFamilyData x) (G : ℝ) (doubleC : Bool) :
    (geometricFrozenFamily hx g).family g.D (g.C doubleC) G -
      (geometricFrozenFamily hx g).determinantZero g.D (g.C doubleC) G =
      ∑ ju ∈ range (g.uIndex + 1), ∑ jv ∈ range (g.vIndex + 1), ∑ negativeW : Bool,
        ∑ jw ∈ range (g.wIndex + 1),
          (geometricFrozenFamily hx g).shell g.D (g.C doubleC) G
            (secondHWindowScale ju) (secondHWindowScale jv) (secondHWindowScale jw) negativeW := by
  have hxold := Threshold.legacy_quarter_le hx
  have hpos := g.caps_pos hxold
  have hu := (secondHRoundHeight_bounds (show (1 : ℝ) ≤ g.uCap by exact_mod_cast hpos.1)).1
  have hv := (secondHRoundHeight_bounds (show (1 : ℝ) ≤ g.vCap by exact_mod_cast hpos.2.1)).1
  have hw := (secondHRoundHeight_bounds (show (1 : ℝ) ≤ g.wCap by exact_mod_cast hpos.2.2)).1
  apply (geometricFrozenFamily hx g).nonzero_sameB_rounded g.D (g.C doubleC) G g.uIndex g.vIndex g.wIndex
  · intro j hj
    have hh := Nat.mul_le_mul_left g.scale (mem_Icc.mp hj).2
    have he : g.scale * j ≤ g.uCap := by
      dsimp only [SharedShortFrozenFamilyData.uCap] at *
      nlinarith only [hh]
    exact he.trans (by exact_mod_cast hu)
  · intro q hq
    have he : (q / g.cl.auxRight) * g.dL ≤ g.vCap := by
      have hh := Nat.mul_le_mul_right g.dL ((Nat.div_le_self q g.cl.auxRight).trans (mem_Ico.mp (g.Qs_window hq)).2.le)
      dsimp only [SharedShortFrozenFamilyData.vCap]
      nlinarith only [hh]
    exact he.trans (by exact_mod_cast hv)
  · intro w hww
    apply mem_erase.mpr
    refine ⟨(mem_erase.mp hww).1, ?_⟩
    have hh := (DIPoisson.mem_finiteFrequencies _ _).mp (mem_erase.mp hww).2
    exact (DIPoisson.mem_finiteFrequencies _ _).mpr (hh.trans (by exact_mod_cast hw))

/-- The complete original frozen family, including determinant zero and both spectral terms. -/
theorem native_family_source_bound {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (g : SharedShortFrozenFamilyData x) (doubleC : Bool) :
    ‖(geometricFrozenFamily hx g).family g.D (g.C doubleC) (overlapCutoff x)‖ ≤
      Threshold.spectralConstant * x ^ nativePowerLoss *
        typeIISource g.Q g.R g.V g.Kt g.Y := by
  let f := geometricFrozenFamily hx g
  let a := 15 * IntervalMean.d + 22 * IntervalMean.v
  let Z := Threshold.spectralConstant * x ^ a * spectralSource g.Q g.R g.V g.Y
  let B := Threshold.spectralConstant * x ^ (a + 4 * IntervalMean.v)
  have hxold := Threshold.legacy_quarter_le hx
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le hxold).le
  have hR0 := (g.R_pos hxold).le
  have hCsp := Threshold.spectralConstant_pos
  have hZ : 0 ≤ Z := by dsimp only [Z]; unfold spectralSource; positivity
  have hspec : 0 ≤ spectralSource g.Q g.R g.V g.Y := by unfold spectralSource; positivity
  have hcounts := g.index_counts hxold
  have htwo : (2 : ℝ) ≤ x ^ IntervalMean.v :=
    ((by norm_num : (2 : ℝ) ≤ 32).trans (SharedShortFrozenFamilyData.fixed_small hxold))
  have hnonzero : ‖f.family g.D (g.C doubleC) (overlapCutoff x) -
      f.determinantZero g.D (g.C doubleC) (overlapCutoff x)‖ ≤ B * spectralSource g.Q g.R g.V g.Y := by
    rw [geometric_rounded_sameB hx g]
    have hterm (ju : ℕ) (hu : ju ∈ range (g.uIndex + 1))
        (jv : ℕ) (hv : jv ∈ range (g.vIndex + 1)) (negativeW : Bool)
        (jw : ℕ) (hw : jw ∈ range (g.wIndex + 1)) :
        ‖f.shell g.D (g.C doubleC) (overlapCutoff x)
          (secondHWindowScale ju) (secondHWindowScale jv) (secondHWindowScale jw) negativeW‖ ≤ Z := by
      exact f.shell_bound_of_geometry hx hR0
        (fun ju _ jv _ jw hjw neg hne => active_shell_geometry hx g _ doubleC neg ju jv jw
          (Nat.lt_succ_iff.mp (mem_range.mp hjw)) hne) hu hv hw negativeW
    calc
      _ ≤ ∑ ju ∈ range (g.uIndex + 1), ∑ jv ∈ range (g.vIndex + 1), ∑ negativeW : Bool,
          ∑ jw ∈ range (g.wIndex + 1), Z := by
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro ju hu
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro jv hv
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro neg hneg
        apply (norm_sum_le _ _).trans
        exact sum_le_sum fun jw hw => hterm ju hu jv hv neg jw hw
      _ = ((g.uIndex + 1 : ℕ) : ℝ) * ((g.vIndex + 1 : ℕ) : ℝ) * 2 *
          ((g.wIndex + 1 : ℕ) : ℝ) * Z := by
        simp only [sum_const, card_range, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
        ring
      _ ≤ x ^ IntervalMean.v * x ^ IntervalMean.v * x ^ IntervalMean.v * x ^ IntervalMean.v * Z := by
        gcongr
        · exact hcounts.1
        · exact hcounts.2.1
        · exact hcounts.2.2
      _ = _ := by
        have he : x ^ IntervalMean.v * x ^ IntervalMean.v * x ^ IntervalMean.v * x ^ IntervalMean.v =
            x ^ (4 * IntervalMean.v) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
          congr 1
          ring
        have hp : x ^ (4 * IntervalMean.v) * x ^ a = x ^ (a + 4 * IntervalMean.v) := by
          rw [← Real.rpow_add hx0]
          congr 1
          ring
        rw [he]
        calc
          _ = Threshold.spectralConstant * (x ^ (4 * IntervalMean.v) * x ^ a) *
              spectralSource g.Q g.R g.V g.Y := by dsimp only [Z]; ring
          _ = _ := by rw [hp]
  have hphys := geometric_physical_window hx g doubleC
  have hz := f.determinantZero_bound hx hphys.1 hphys.2.1 hR0 hphys.2.2.1 hphys.2.2.2 (overlapCutoff x)
  have hbase : x ^ (8 * IntervalMean.v) ≤ B := by
    have he := Real.rpow_le_rpow_of_exponent_le hx1
      (by dsimp only [a]; norm_num [IntervalMean.d, IntervalMean.v] : 8 * IntervalMean.v ≤ a + 4 * IntervalMean.v)
    exact he.trans (by simpa only [one_mul, B] using (mul_le_mul_of_nonneg_right
      Threshold.one_le_spectralConstant (Real.rpow_nonneg hx0.le (a + 4 * IntervalMean.v))))
  have hdiag : ‖f.determinantZero g.D (g.C doubleC) (overlapCutoff x)‖ ≤
      B * ((g.Kt : ℝ) * (g.Q : ℝ) ^ 2 * g.R ^ 2 * (g.V : ℝ) ^ 2 * g.Y) := by
    apply hz.trans
    have hh := mul_le_mul_of_nonneg_right hbase
      (show 0 ≤ (g.Kt : ℝ) * (g.Q : ℝ) ^ 2 * g.R ^ 2 * (g.V : ℝ) ^ 2 * g.Y by positivity)
    convert hh using 1 <;> dsimp only [f, geometricFrozenFamily, geometricMappedFamily] <;> ring
  have hsum : ‖f.family g.D (g.C doubleC) (overlapCutoff x)‖ ≤
      B * typeIISource g.Q g.R g.V g.Kt g.Y := by
    have hh := (norm_add_le (f.family g.D (g.C doubleC) (overlapCutoff x) -
      f.determinantZero g.D (g.C doubleC) (overlapCutoff x))
      (f.determinantZero g.D (g.C doubleC) (overlapCutoff x))).trans (add_le_add hnonzero hdiag)
    simpa only [sub_add_cancel] using hh.trans_eq (by unfold typeIISource spectralSource; ring)
  apply hsum.trans
  apply mul_le_mul_of_nonneg_right _ (by unfold typeIISource; positivity)
  apply mul_le_mul_of_nonneg_left _ hCsp.le
  exact Real.rpow_le_rpow_of_exponent_le hx1 (by
    dsimp only [a]
    norm_num [nativePowerLoss, IntervalMean.d, IntervalMean.v])

end
end Erdos287.ClassicalDI.SharedShort
