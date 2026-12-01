import Erdos287.ClassicalDI.Selberg.Gap
import Erdos287.ClassicalDI.CorrectedBound.Family
import Erdos287.ClassicalDI.CorrectedBound.NativeColumnTrace

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  BesselTransform DIBilinear DIAverage
open scoped ComplexConjugate Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem bandRadialCoefficient_selberg_support {N : ℕ} (hN : 0 < N) (T : ℝ)
    (n : ℤ) (hn : n ≠ 0) :
    ∀ᵐ r : spectrum ℝ (bandLaplacian hN T)
      ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandRadialCoefficient hN T n hn), r.val ∈ Icc (3 / 16) T := by
  have hnI : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0 := by
    intro k hk
    exact (Finset.mem_singleton.mp hk) ▸ hn
  have hh := Selberg.bandCoefficientVector_selberg_support hN T {n} (fun _ => 1) hnI
  rwa [bandCoefficientVector_singleton hN T n hn hnI] at hh

theorem mixed_band_bound {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (T : ℝ) (hT : 1 / 4 ≤ T)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y L V Cgeo : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hL : 0 < L)
    (hlevel : L ≤ (u * v : ℕ))
    (hscale : Y ^ 2 * P * Q = Cgeo ^ 2 * V * L) (g : LogTest Y) (hY : 1 ≤ Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q) (same : Bool) :
    ‖CorrectedBound.mixedBandPairing w hu hv T g hY I J a b hn0 hm0 same‖ ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) *
        classicalGain L V Cgeo) *
      Real.sqrt (Real.exp 301000 * (1 + P / (u * v : ℕ)) *
        (∑ n ∈ I, ‖a n‖ ^ 2) +
          IntervalMean.surfaceMass (Nat.mul_pos hu hv) (L ^ 2 / P) I a hn0) *
      Real.sqrt ((Real.exp 301000 + 100000000) * (1 + Q / (u * v : ℕ)) *
        ∑ n ∈ J, ‖b n‖ ^ 2) :=
  mixed_band_bound_of_support w hu hv T hT I J a b hP hQ hL hlevel hscale g hY
    hn0 hm0 hnP hmQ
    (Selberg.bandCoefficientVector_selberg_support (Nat.mul_pos hu hv) T
      I (fun n => conj (a n)) hn0)
    (Selberg.bandCoefficientVector_selberg_support (Nat.mul_pos hu hv) T J b hm0) same

theorem family_cauchy {U V P Q Cgeo D Y d : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hd : 0 ≤ d)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (same : Bool) (T : ℝ) (hT : 1 / 4 ≤ T) :
    ‖mixedFamily D T I J a b hn0 hm0 g hY same‖ ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) *
        classicalGain (U * V) V Cgeo) *
      Real.sqrt (2 * D ^ 2 * U *
        ∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P ((U * V) ^ 2 / P) I a hn0 q) *
      Real.sqrt ((Real.exp 301000 + 100000000) * (1 + Q / (U * V)) *
        ∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖ ^ 2) :=
  family_cauchy_of_support hU hV hP hQ hD hd I J a b hn0 hm0 g hY hg hscale hnP hmQ
    same T hT
    (fun q => Selberg.bandCoefficientVector_selberg_support
      (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q))
      T I (fun n => conj (a n)) hn0)
    (fun q => Selberg.bandCoefficientVector_selberg_support
      (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T J (b q) hm0)

theorem native_sameSign_mixed_columns_trace {u v : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Tendsto (fun j : ℕ => mixedHolomorphicPairing w (by omega : 0 < u) g I J a b -
      inner ℂ
        (CuspTransport.unitary w (by omega : 0 < u)
          (natBandColumn (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) I a))
        (complexContinuousCalculus
          (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
          (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
          (CorrectedBound.completeSameSignProfile
            (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) g hY)
          (natBandColumn (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) J b))) atTop
      (𝓝 (sameSignMixedGeometry (by omega : 0 < u) hv I J a b hm hn g
        (zero_lt_one.trans_le hY))) :=
  native_sameSign_mixed_columns_trace_of_support w hu hv I J a b hm hn g hY
    (fun T m hmI => bandRadialCoefficient_selberg_support
      (Nat.mul_pos (by omega : 0 < u) hv) T (m : ℤ) (by exact_mod_cast (hm m hmI).ne'))
    (fun T n hnJ => bandRadialCoefficient_selberg_support
      (Nat.mul_pos (by omega : 0 < u) hv) T (n : ℤ) (by exact_mod_cast (hn n hnJ).ne'))

end

end Erdos287.ClassicalDI.CorrectedBound
