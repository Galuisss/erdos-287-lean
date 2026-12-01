import Erdos287.SpectralProbe.SingleExchange.Partition
import Erdos287.SpectralProbe.ExchangeBudget.Signed
import Erdos287.SpectralProbe.SourceCoercivity
import Erdos287.SpectralProbe.SourceWindowMean

/-! Corrected native trace decomposition and actual source exceptional-mass extraction. -/

namespace Erdos287.SpectralProbe.SingleExchange

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution BesselTransform ExchangeBudget
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def nativeTraceBandPairing {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (N : ℕ+) (U : ℝ)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ := by
  letI : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  exact holomorphicPairing g (N : ℕ) I a b - positiveBandPairing g N.pos U I a b hn0

theorem nativeTraceBandPairing_partition {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (N : ℕ+)
    (U : ℝ) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hgap : RadialGap N.pos U I hn0) :
    nativeTraceBandPairing g hY N U I a b hn0 =
      -Signed.spectralError g hY N U I a b hn0 -
        exceptionalPairing g hY N.pos U I (fun n => conj (a n)) (fun n => conj (b n)) hn0 +
        quarterBilinearPairing g hY N.pos U I (fun n => conj (a n)) (fun n => conj (b n)) hn0 := by
  letI : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  unfold nativeTraceBandPairing
  rw [positiveBandPairing_partition g hY N.pos U hU I a b hn0 hgap]
  unfold Signed.spectralError
  ring

def sourceExceptionalEnvelope {Y L : ℝ} (hY : 1 ≤ Y) (U : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℝ :=
  ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊, levelLogWeightReal (Real.log ((l : ℝ) / L)) *
    exceptionalSurfaceMass l.pos U Y I a hn0

def sourceNativeTrace {Y : ℝ} (hY : 1 ≤ Y) (L U : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊, levelLogWeight (Real.log ((l : ℝ) / L)) *
    nativeTraceBandPairing (sourceLogTest Y hY) hY l U I (fun n => conj (a n)) (fun n => conj (a n)) hn0

def sourceQuarterPairing {Y : ℝ} (hY : 1 ≤ Y) (L U : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊, levelLogWeight (Real.log ((l : ℝ) / L)) *
    quarterSameSignPairing (sourceLogTest Y hY) hY l.pos U I a hn0

theorem exceptionalRealMean_le_sourceEnvelope {L Y : ℝ} (hL : 0 < L) (hY : 1 ≤ Y)
    (U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    exceptionalRealMean L U Y I a hn0 ≤ sourceExceptionalEnvelope (L := L) hY U I a hn0 := by
  classical
  let F : ℕ+ → ℝ := fun l => exceptionalSurfaceMass l.pos U Y I a hn0
  have hsub : positiveSpectralWindow L ⊆ positiveLevelRange ⌊9 * L⌋₊ := by
    intro l hl
    have hh := (mem_positiveSpectralWindow L l).mp hl
    apply (mem_positiveLevelRange_floor _ l).mpr
    exact (spectralLevelWindow_upper hh hL.le).trans (by linarith)
  have hw (l : ℕ+) (hl : l ∈ positiveSpectralWindow L) : levelLogWeightReal (Real.log ((l : ℝ) / L)) = 1 := by
    have hh := (mem_positiveSpectralWindow L l).mp hl
    have he := levelLogWeight_dyadic_one hL (spectralLevelWindow_lower hh).le (spectralLevelWindow_upper hh hL.le)
    exact Complex.ofReal_injective he
  have he : exceptionalRealMean L U Y I a hn0 = ∑ l ∈ positiveSpectralWindow L,
      levelLogWeightReal (Real.log ((l : ℝ) / L)) * F l := by
    calc
      _ = ∑ l ∈ positiveSpectralWindow L, F l := (sum_positiveSpectralWindow L F).symm
      _ = _ := Finset.sum_congr rfl (fun l hl => by rw [hw l hl, one_mul])
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l hl hn =>
    mul_nonneg (levelLogWeightReal_bounds _).1 (exceptionalSurfaceMass_nonneg l.pos U (by linarith) I a hn0))

theorem sourceEnvelope_le_nativeTrace {L Y : ℝ} (hY : 1 ≤ Y) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hgap : ∀ l ∈ positiveLevelRange ⌊9 * L⌋₊, RadialGap l.pos U I hn0) :
    sourceExceptionalEnvelope (L := L) hY U I a hn0 ≤
      16 * ((Signed.sourceSpectralError hY L U I (fun n => conj (a n)) hn0).re -
        (sourceQuarterPairing hY L U I a hn0).re + (sourceNativeTrace hY L U I a hn0).re) := by
  classical
  have hp (l : ℕ+) (hl : l ∈ positiveLevelRange ⌊9 * L⌋₊) :
      exceptionalSurfaceMass l.pos U Y I a hn0 ≤ 16 *
        ((Signed.spectralError (sourceLogTest Y hY) hY l U I (fun n => conj (a n)) (fun n => conj (a n)) hn0).re -
          (quarterSameSignPairing (sourceLogTest Y hY) hY l.pos U I a hn0).re +
          (nativeTraceBandPairing (sourceLogTest Y hY) hY l U I (fun n => conj (a n)) (fun n => conj (a n)) hn0).re) := by
    have hco := exceptionalSurfaceMass_le_source_quadratic l.pos U hU Y hY I a hn0
    have ht := nativeTraceBandPairing_partition (sourceLogTest Y hY) hY l U hU I
      (fun n => conj (a n)) (fun n => conj (a n)) hn0 (hgap l hl)
    simp only [Complex.conj_conj] at ht
    have hre := congrArg Complex.re ht
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re] at hre
    change exceptionalSurfaceMass l.pos U Y I a hn0 ≤ -16 * (exceptionalPairing (sourceLogTest Y hY) hY l.pos U I a a hn0).re at hco
    change _ = _ - (exceptionalPairing (sourceLogTest Y hY) hY l.pos U I a a hn0).re +
      (quarterSameSignPairing (sourceLogTest Y hY) hY l.pos U I a hn0).re at hre
    linarith
  unfold sourceExceptionalEnvelope
  have hh := Finset.sum_le_sum (fun l hl => mul_le_mul_of_nonneg_left (hp l hl)
    (levelLogWeightReal_bounds (Real.log ((l : ℝ) / L))).1)
  apply hh.trans_eq
  simp only [Signed.sourceSpectralError, sourceQuarterPairing, sourceNativeTrace, Complex.re_sum,
    Complex.mul_re, levelLogWeight, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  ring

end
end Erdos287.SpectralProbe.SingleExchange
