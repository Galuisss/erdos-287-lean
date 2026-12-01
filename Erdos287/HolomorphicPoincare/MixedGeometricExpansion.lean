module

public import Erdos287.HolomorphicPoincare.MixedFourierParameters
public import Erdos287.HolomorphicPoincare.MixedModulusBlock

/-! The complete mixed holomorphic Fourier expansion with genuine square-root moduli. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve
open scoped MatrixGroups ModularForm

set_option backward.isDefEq.respectTransparency false

theorem fourierCoefficient_series_mixed_holomorphic_geometric {u v : ℕ} (w : Data u v)
    (hu : 1 < u) (hv : 0 < v) {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (series (u * v) k n ∣[((2 * k : ℕ) : ℤ)] normalizerGL w (by omega)) m hy =
      ∑' q : MixedModulus u v, mixedKloostermanSum q n m *
        ∫ t : ℝ, geometricKernel k n m (mixedRealModulus q) (mixedRealModulus_ne_zero (by omega) q) hy t := by
  classical
  let F : MixedRowParameters u v → ℂ := fun p =>
    fourierCoefficient (realHolomorphicTerm k n ((mixedParameterData p).element (by omega))) m hy
  have hF : Summable F := summable_fourierCoefficient_mixedParameters w hu hv hk n m hy
  rw [fourierCoefficient_series_slash_mixedParameters w hu hv hk n m hy]
  change (∑' p, F p) = _
  rw [hF.tsum_sigma]
  apply tsum_congr
  intro q
  have hq := hF.sigma_factor q
  rw [hq.tsum_prod, tsum_fintype]
  rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun d hd => hq.prod_factor d)]
  exact (hasSum_mixed_holomorphic_modulusBlock (by omega : 0 < u) q (by omega : 1 ≤ k) n m hy).tsum_eq

theorem summable_mixed_holomorphic_geometric {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    Summable (fun q : MixedModulus u v => mixedKloostermanSum q n m *
      ∫ t : ℝ, geometricKernel k n m (mixedRealModulus q) (mixedRealModulus_ne_zero (by omega) q) hy t) := by
  let F : MixedRowParameters u v → ℂ := fun p =>
    fourierCoefficient (realHolomorphicTerm k n ((mixedParameterData p).element (by omega))) m hy
  have hF : Summable F := summable_fourierCoefficient_mixedParameters w hu hv hk n m hy
  have hi := hF.sigma
  apply hi.congr
  intro q
  have hq := hF.sigma_factor q
  rw [hq.tsum_prod, tsum_fintype]
  rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun d hd => hq.prod_factor d)]
  exact (hasSum_mixed_holomorphic_modulusBlock (by omega : 0 < u) q (by omega : 1 ≤ k) n m hy).tsum_eq

end
end Erdos287.HolomorphicPoincare
