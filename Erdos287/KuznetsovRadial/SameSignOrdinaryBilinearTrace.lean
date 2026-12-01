import Erdos287.KuznetsovRadial.SameSignOrdinaryTrace
import Erdos287.KuznetsovRadial.SameSignMatrixColumns
import Erdos287.SpectralProbe.ExchangeBudget.Measurable

/-! The complete ordinary same-sign trace for the original finite integer Fourier columns. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

lemma native_sameSign_ordinary_trace_integer {N : ℕ} [NeZero N] (hN : 0 < N)
    {n m : ℤ} (hn : 0 < n) (hm : 0 < m) (hn0 : n ≠ 0) (hm0 : m ≠ 0)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Tendsto (fun j : ℕ => neumannHolomorphicSpectrum g N n.natAbs m.natAbs -
      spectrumMatrixSpectralIntegral (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (fun t => sameSignPositiveMultiplier g (t : ℝ))
        (bandRadialCoefficient hN (j : ℝ) m hm0) (bandRadialCoefficient hN (j : ℝ) n hn0)) atTop
      (𝓝 (ordinaryPhysicalGeometricSum N hn0 hm0
        (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) g.physical)) := by
  lift n to ℕ using hn.le
  lift m to ℕ using hm.le
  have hnN : 0 < n := by exact_mod_cast hn
  have hmN : 0 < m := by exact_mod_cast hm
  simpa only [Int.natAbs_natCast, sameSignOrdinaryMaassBandPairing] using
    native_sameSign_ordinary_trace hN hnN hmN g hY

/-- The original finite-column same-sign Kuznetsov trace, in the exact holomorphic budget convention. -/
theorem native_sameSign_ordinary_bilinear_trace {N : ℕ} [NeZero N] (hN : 0 < N)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn : ∀ n ∈ I, 0 < n)
    (hn0 : ∀ n ∈ I, n ≠ 0) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Tendsto (fun j : ℕ => ExchangeBudget.holomorphicPairing g N I a b -
      spectrumMatrixSpectralIntegral (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (fun t => sameSignPositiveMultiplier g (t : ℝ))
        (bandCoefficientVector hN (j : ℝ) I a hn0) (bandCoefficientVector hN (j : ℝ) I b hn0)) atTop
      (𝓝 (∑ n : I, ∑ m : I, (star (a m) * b n) * ordinaryPhysicalGeometricSum N
        (hn0 n n.property) (hn0 m m.property)
        (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) g.physical)) := by
  classical
  let f (j : ℕ) (n m : I) : ℂ := (star (a m) * b n) *
    (neumannHolomorphicSpectrum g N (n : ℤ).natAbs (m : ℤ).natAbs -
      spectrumMatrixSpectralIntegral (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (fun t => sameSignPositiveMultiplier g (t : ℝ))
        (bandRadialCoefficient hN (j : ℝ) m (hn0 m m.property))
        (bandRadialCoefficient hN (j : ℝ) n (hn0 n n.property)))
  have ht : Tendsto (fun j : ℕ => ∑ n : I, ∑ m : I, f j n m) atTop
      (𝓝 (∑ n : I, ∑ m : I, (star (a m) * b n) * ordinaryPhysicalGeometricSum N
        (hn0 n n.property) (hn0 m m.property)
        (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) g.physical)) := by
    apply tendsto_finsetSum
    intro n hnI
    apply tendsto_finsetSum
    intro m hmI
    exact (native_sameSign_ordinary_trace_integer hN (hn n n.property) (hn m m.property)
      (hn0 n n.property) (hn0 m m.property) g hY).const_mul _
  have hH : ExchangeBudget.holomorphicPairing g N I a b =
      ∑ n : I, ∑ m : I, (star (a m) * b n) *
        neumannHolomorphicSpectrum g N (n : ℤ).natAbs (m : ℤ).natAbs := by
    unfold ExchangeBudget.holomorphicPairing
    rw [← Finset.sum_coe_sort I (fun n : ℤ => ∑ m ∈ I, (b n * conj (a m)) *
      neumannHolomorphicSpectrum g N n.natAbs m.natAbs)]
    apply Finset.sum_congr rfl
    intro n hnI
    rw [← Finset.sum_coe_sort I (fun m : ℤ => (b n * conj (a m)) *
      neumannHolomorphicSpectrum g N (n : ℤ).natAbs m.natAbs)]
    apply Finset.sum_congr rfl
    intro m hmI
    simp only [starRingEnd_apply]
    ring
  have he (j : ℕ) : ExchangeBudget.holomorphicPairing g N I a b -
      spectrumMatrixSpectralIntegral (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (fun t => sameSignPositiveMultiplier g (t : ℝ))
        (bandCoefficientVector hN (j : ℝ) I a hn0) (bandCoefficientVector hN (j : ℝ) I b hn0) =
      ∑ n : I, ∑ m : I, f j n m := by
    have hM := sameSignPositiveMultiplier_band_columns_eq_sum hN (by positivity : (0 : ℝ) ≤ j)
      g hY I I a b hn0 hn0
    rw [Finset.sum_comm] at hM
    rw [hH, hM]
    simp only [f, mul_sub, Finset.sum_sub_distrib]
  simpa only [← he] using ht

end

end Erdos287.KuznetsovRadial
