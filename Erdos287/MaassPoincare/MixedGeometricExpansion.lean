module

public import Erdos287.MaassPoincare.MixedFourierParameters

/-! The full actual mixed-cusp Fourier--Kloosterman expansion. -/

@[expose] public section

namespace Erdos287.MaassPoincare

noncomputable section

open CuspNormalizer

set_option backward.isDefEq.respectTransparency false

/-- Exact geometric expansion at distinct normalized cusps, with the inverse-level arithmetic
parameter and square-root modulus determined by the actual cusp matrix. -/
theorem fourierCoefficient_series_mixed_geometric {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (fun z => series (u * v) n φ (w.element (by omega) • z)) m hy =
      ∑' q : MixedModulus u v,
        kloostermanSum (v * q.val) m
          (n * ((((ZMod.unitOfIsCoprime (u : ℤ) q.property.2)⁻¹ : (ZMod (v * q.val))ˣ) : ZMod (v * q.val)).val : ℕ)) *
          ∫ t : ℝ, geometricFourierKernel n m φ (Real.sqrt (u : ℝ) * (v * q.val : ℕ))
            (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < u by omega))).ne'
              (by exact_mod_cast q.property.1.ne')) hy t := by
  classical
  let F : MixedRowParameters u v → ℂ := fun p =>
    fourierCoefficient (fun z => seed n φ ((mixedParameterData p).element (by omega) • z)) m hy
  have hF : Summable F := summable_of_hasFiniteSupport
    (fourierCoefficient_mixedParameters_hasFiniteSupport w hu hv n m φ hb hcut hy)
  rw [fourierCoefficient_series_mixedParameters w hu hv n m hφ hb hcut hy]
  change (∑' p, F p) = _
  rw [hF.tsum_sigma]
  apply tsum_congr
  intro q
  have hq := hF.sigma_factor q
  rw [hq.tsum_prod, tsum_fintype]
  rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun d hd => hq.prod_factor d)]
  exact (hasSum_mixed_modulus_fourierBlock (by omega) q n m hφ hb hcut hy).tsum_eq

end
end Erdos287.MaassPoincare
