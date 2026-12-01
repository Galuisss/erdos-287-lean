module

public import Erdos287.HolomorphicPoincare.MixedGeometricExpansion
public import Erdos287.HolomorphicPoincare.BesselTrace

/-! The complete native mixed-cusp holomorphic J-Bessel trace in every even weight at least four. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve
open scoped MatrixGroups ModularForm

set_option backward.isDefEq.respectTransparency false

theorem qCoefficient_cuspTranslate_bessel_trace {u v : ℕ} [NeZero (u * v)] (w : Data u v)
    (hu : 1 < u) (hv : 0 < v) {k n m : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hm : 0 < m) :
    qCoefficient (cuspTranslate w (by omega) (cuspForm (N := u * v) hk hn)) m =
      ∑' q : MixedModulus u v, mixedKloostermanSum q n m *
        traceKernel (2 * k) n m (mixedRealModulus q) := by
  let E : ℂ := Real.exp (-2 * Real.pi * m)
  have hE : E ≠ 0 := by dsimp only [E]; exact_mod_cast Real.exp_ne_zero _
  have hmI : (0 : ℤ) < m := by exact_mod_cast hm
  have hnativ := fourierCoefficient_native
    (cuspTranslate w (by omega) (cuspForm (N := u * v) hk hn)) m (by norm_num : (0 : ℝ) < 1)
  change fourierCoefficient (series (u * v) k n ∣[((2 * k : ℕ) : ℤ)] normalizerGL w (by omega)) m
    (by norm_num : (0 : ℝ) < 1) = _ at hnativ
  simp only [mul_one] at hnativ
  have hgeo := fourierCoefficient_series_mixed_holomorphic_geometric w hu hv hk n (m : ℤ)
    (by norm_num : (0 : ℝ) < 1)
  have hkernel (q : MixedModulus u v) :
      (∫ t : ℝ, geometricKernel k n m (mixedRealModulus q) (mixedRealModulus_ne_zero (by omega) q)
        (by norm_num : (0 : ℝ) < 1) t) = traceKernel (2 * k) n m (mixedRealModulus q) * E := by
    have hq : 0 < mixedRealModulus q := lt_of_lt_of_le zero_lt_one (mixedRealModulus_one_le (by omega : 0 < u) q)
    simpa only [Int.cast_natCast, mul_one, E] using integral_geometricKernel_eq_traceKernel
      (by omega : 1 ≤ k) hn hmI hq (by norm_num : (0 : ℝ) < 1)
  apply mul_left_cancel₀ hE
  rw [← hnativ, hgeo]
  simp_rw [hkernel]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro q
  ac_rfl

theorem peterssonVector_mixed_gram_bessel_trace {u v : ℕ} [NeZero (u * v)] (w : Data u v)
    (hu : 1 < u) (hv : 0 < v) {k n m : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hm : 0 < m) :
    inner ℂ (peterssonVector (cuspForm (N := u * v) hk hm))
      (peterssonVector (cuspTranslate w (by omega) (cuspForm (N := u * v) hk hn))) =
        (((2 * k - 2).factorial : ℝ) / (4 * Real.pi * m) ^ (2 * k - 1) : ℝ) *
          ∑' q : MixedModulus u v, mixedKloostermanSum q n m * traceKernel (2 * k) n m (mixedRealModulus q) := by
  rw [peterssonVector_inner_eq_qCoefficient hk hm, qCoefficient_cuspTranslate_bessel_trace w hu hv hk hn hm]

end
end Erdos287.HolomorphicPoincare
