import Erdos287.ClassicalDI.IntervalMean.Coercivity
import Erdos287.ClassicalDI.IntervalMean.Geometry
import Erdos287.SpectralProbe.ExchangeBudget.Signed
import Erdos287.KuznetsovRadial.SameSignOrdinaryBilinearTrace

/-! The source exceptional mean is extracted from the actual complete same-sign trace. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def nativeTraceBandPairing {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (N : ℕ+) (U : ℝ)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ := by
  letI : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  exact ExchangeBudget.holomorphicPairing g (N : ℕ) I a b -
    positiveBandPairing g N.pos U I a b hn0

theorem nativeTraceBandPairing_partition {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (N : ℕ+)
    (U : ℝ) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    nativeTraceBandPairing g hY N U I a b hn0 =
      -ExchangeBudget.Signed.spectralError g hY N U I a b hn0 -
        exceptionalPairing g hY N.pos U I (fun n => conj (a n)) (fun n => conj (b n)) hn0 := by
  letI : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  unfold nativeTraceBandPairing
  rw [positiveBandPairing_partition g hY N.pos U hU I a b hn0]
  unfold ExchangeBudget.Signed.spectralError
  ring

theorem nativeTraceBandPairing_tendsto {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (N : ℕ+)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn : ∀ n ∈ I, 0 < n) (hn0 : ∀ n ∈ I, n ≠ 0) :
    Tendsto (fun j : ℕ => nativeTraceBandPairing g hY N (j : ℝ) I a b hn0) atTop
      (𝓝 (physicalBilinear g (zero_lt_one.trans_le hY) N I a b hn0)) := by
  letI : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  simpa only [nativeTraceBandPairing, positiveBandPairing, physicalBilinear] using
    native_sameSign_ordinary_bilinear_trace N.pos I a b hn hn0 g hY

def sourceEnvelope {Y : ℝ} (hY : 1 ≤ Y) (L : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℝ :=
  ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊, Tests.levelWeightReal (Real.log ((l : ℝ) / L)) *
    surfaceMass l.pos Y I a hn0

def sourceNativeTrace {Y : ℝ} (hY : 1 ≤ Y) (L U : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊, Tests.levelWeight (Real.log ((l : ℝ) / L)) *
    nativeTraceBandPairing (Tests.logTest Y hY) hY l U I (fun n => conj (a n)) (fun n => conj (a n)) hn0

def sourceSpectralError {Y : ℝ} (hY : 1 ≤ Y) (L U : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊, Tests.levelWeight (Real.log ((l : ℝ) / L)) *
    ExchangeBudget.Signed.spectralError (Tests.logTest Y hY) hY l U I
      (fun n => conj (a n)) (fun n => conj (a n)) hn0

theorem mean_le_sourceEnvelope {L Y : ℝ} (hL : 0 < L) (hY : 1 ≤ Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    mean L Y I a hn0 ≤ sourceEnvelope hY L I a hn0 := by
  classical
  let F : ℕ+ → ℝ := fun l => Tests.levelWeightReal (Real.log ((l : ℝ) / L)) * surfaceMass l.pos Y I a hn0
  let emb : levelWindow L ↪ ℕ+ :=
    ⟨fun N => ⟨N.val, levelWindow_pos N.property⟩, fun a b h => Subtype.ext (congrArg PNat.val h)⟩
  let W := (levelWindow L).attach.map emb
  have hs : W ⊆ positiveLevelRange ⌊9 * L⌋₊ := by
    intro l hl
    obtain ⟨N, hN, rfl⟩ := Finset.mem_map.mp hl
    apply (mem_positiveLevelRange_floor _ _).mpr
    exact (levelWindow_upper N.property).le.trans (by linarith)
  have he : mean L Y I a hn0 = ∑ l ∈ W, F l := by
    rw [Finset.sum_map]
    unfold mean
    rw [← Finset.univ_eq_attach]
    apply Finset.sum_congr rfl
    intro N hN
    have hw := Tests.levelWeight_dyadic_one hL (levelWindow_lower N.property) (levelWindow_upper N.property).le
    have hwR : Tests.levelWeightReal (Real.log ((N.val : ℝ) / L)) = 1 := Complex.ofReal_injective hw
    dsimp only [F,emb,Function.Embedding.coeFn_mk]
    change surfaceMass (levelWindow_pos N.property) Y I a hn0 =
      Tests.levelWeightReal (Real.log ((N.val : ℝ)/L))*surfaceMass (levelWindow_pos N.property) Y I a hn0
    rw [hwR,one_mul]
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun l _ _ =>
    mul_nonneg (Tests.levelWeightReal_bounds _).1 (surfaceMass_nonneg l.pos (by linarith) I a hn0))

theorem sourceEnvelope_le_nativeTrace {L Y : ℝ} (hY : 1 ≤ Y) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    sourceEnvelope hY L I a hn0 ≤
      16 * ((sourceSpectralError hY L U I a hn0).re + (sourceNativeTrace hY L U I a hn0).re) := by
  classical
  have hp (l : ℕ+) : surfaceMass l.pos Y I a hn0 ≤
      16 * ((ExchangeBudget.Signed.spectralError (Tests.logTest Y hY) hY l U I
        (fun n => conj (a n)) (fun n => conj (a n)) hn0).re +
        (nativeTraceBandPairing (Tests.logTest Y hY) hY l U I
          (fun n => conj (a n)) (fun n => conj (a n)) hn0).re) := by
    have hc := surfaceMass_le_source_pairing l.pos U hU Y hY I a hn0
    rw [nativeTraceBandPairing_partition _ hY l U hU]
    simp only [Complex.sub_re,Complex.neg_re,Complex.conj_conj] at hc ⊢
    convert hc using 1 <;> ring
  unfold sourceEnvelope sourceSpectralError sourceNativeTrace
  simp only [Complex.re_sum, Complex.mul_re, Tests.levelWeight, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  have h := mul_le_mul_of_nonneg_left (hp l)
    (Tests.levelWeightReal_bounds (Real.log ((l : ℝ)/L))).1
  convert h using 1 <;> ring

end
end Erdos287.ClassicalDI.IntervalMean
