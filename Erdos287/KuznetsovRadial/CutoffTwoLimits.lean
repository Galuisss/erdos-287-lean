import Erdos287.KuznetsovRadial.CutoffPairingTail
import Erdos287.KuznetsovRadial.TwoLimits

/-! Removal of the actual Watson cutoff after taking the genuine surface band limit. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def diBandPairing {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (φ : ℝ → ℂ) : ℂ :=
  inner ℂ (bandCoefficientVector hN U I (fun n => conj (a n)) hn0)
    (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (diTestProfile (operatorCoordinate (bandLaplacian hN U)) φ)
        (bandCoefficientVector hN U J (fun m => conj (b m)) hm0))

theorem cutoffBandPairing_tendsto {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l Hgt : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ Hgt) :
    Tendsto (cutoffBandPairing hN U I J a b hn0 hm0 φ) atTop
      (𝓝 (diBandPairing hN U I J a b hn0 hm0 φ)) := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let u := bandCoefficientVector hN U I (fun n => conj (a n)) hn0
  let v := bandCoefficientVector hN U J (fun m => conj (b m)) hm0
  have hp := cutoffDITestProfile_tendsto (operatorCoordinate M) hφ hl hcut
  have hop := (complexCFCRealMap M hM).continuous.continuousAt.tendsto.comp hp
  have hvec := (ContinuousLinearMap.apply ℂ (Lp ℂ 2 (quotientArea N)) v).continuous.continuousAt.tendsto.comp hop
  have hh := (innerSL ℂ u).continuous.continuousAt.tendsto.comp hvec
  exact hh

/-- For the actual coefficient vectors and native DI multiplier, the uniform surface-PVM
tail proves the two-limit interchange. The scalar cutoff traces may be supplied by either
genuine cusp geometry. -/
theorem diBandPairing_tendsto_of_cutoff_trace {N : ℕ} (hN : 0 < N)
    {Y l : ℝ} (g : LogTest Y) (hY : 0 < Y) (hl : 0 < l)
    (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j : ℕ => cutoffBandPairing hN (j : ℝ) I J a b hn0 hm0 g.physical D)
      atTop (𝓝 (G D))) (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => diBandPairing hN (j : ℝ) I J a b hn0 hm0 g.physical) atTop (𝓝 L) := by
  let E₁ := (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2
  let E₂ := (1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2
  let R : ℕ → ℝ := fun j =>
    ((cutoffFifthDecayBudget g l / (1 + Real.sqrt ((j : ℝ) - 1 / 4))) * Real.exp 301000) ^ 2 * E₁ * E₂
  have hφ := logTest_physical_continuous g hY
  have hcut : ∀ x, g.physical x ≠ 0 → Real.exp (-10) / Y ≤ x ∧ x ≤ Real.exp 10 / Y :=
    fun x hx => ⟨(logTest_physical_support g hY hx).1, (logTest_physical_support g hY hx).2.1⟩
  apply tendsto_of_uniform_band_sq_tail
    (fun j : ℕ => cutoffBandPairing hN (j : ℝ) I J a b hn0 hm0 g.physical)
    (fun j : ℕ => diBandPairing hN (j : ℝ) I J a b hn0 hm0 g.physical) G L R 1
  · intro j
    exact cutoffBandPairing_tendsto hN (j : ℝ) I J a b hn0 hm0 hφ
      (div_pos (Real.exp_pos _) hY) hcut
  · exact hG
  · exact hL
  · have hnat : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have harg : Tendsto (fun j : ℕ => (j : ℝ) - 1 / 4) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(1 / 4 : ℝ)) hnat
    have hden : Tendsto (fun j : ℕ => 1 + Real.sqrt ((j : ℝ) - 1 / 4)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (Real.tendsto_sqrt_atTop.comp harg)
    have hh := (((tendsto_const_nhds (x := cutoffFifthDecayBudget g l)).div_atTop hden).mul_const
      (Real.exp 301000)).pow 2 |>.mul_const E₁ |>.mul_const E₂
    simpa only [R, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh
  · intro j hj k hjk D hD
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact cutoffBandPairing_uniform_tail hN (by linarith : (1 / 4 : ℝ) ≤ j)
      (by exact_mod_cast hjk : (j : ℝ) ≤ k) g hY hl hlower hD I J a b hP hQ hn0 hm0 hnP hmQ

end

end Erdos287.KuznetsovRadial
