module

public import Erdos287.MaassPoincare.MixedRowUnfolding

/-! The complete actual mixed-cusp modulus block, with all units and integer translations. -/

@[expose] public section

namespace Erdos287.MaassPoincare

noncomputable section

open CuspNormalizer MeasureTheory

set_option backward.isDefEq.respectTransparency false

lemma hasSum_mixed_modulus_fourierBlock {u v : ℕ} (hu : 0 < u) (q : MixedModulus u v) (n m : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℤ => ∑ d : (ZMod (v * q.val))ˣ,
      fourierCoefficient (fun z => seed n φ
        ((((mixedRowOfUnit u v q.val q.property.2 d).datum).rightShift k).element hu • z)) m hy)
      (kloostermanSum (v * q.val) m
        (n * ((((ZMod.unitOfIsCoprime (u : ℤ) q.property.2)⁻¹ : (ZMod (v * q.val))ˣ) : ZMod (v * q.val)).val : ℕ)) *
        ∫ t : ℝ, geometricFourierKernel n m φ (Real.sqrt (u : ℝ) * (v * q.val : ℕ))
          (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne'
            (by exact_mod_cast q.property.1.ne')) hy t) := by
  have hq : (v : ℝ) * q.val ≠ 0 := by
    rw [← Nat.cast_mul]
    exact_mod_cast q.property.1.ne'
  let F := ∫ t : ℝ, geometricFourierKernel n m φ (Real.sqrt (u : ℝ) * (v * q.val : ℕ))
    (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne'
      (by exact_mod_cast q.property.1.ne')) hy t
  have hh : HasSum (fun k : ℤ => ∑ d : (ZMod (v * q.val))ˣ,
      fourierCoefficient (fun z => seed n φ
        ((((mixedRowOfUnit u v q.val q.property.2 d).datum).rightShift k).element hu • z)) m hy)
      (∑ d : (ZMod (v * q.val))ˣ,
        (phase n (((mixedRowOfUnit u v q.val q.property.2 d).datum.a : ℝ) / (v * q.val : ℕ)) *
          phase m (((d : ZMod (v * q.val)).val : ℝ) / (v * q.val : ℕ))) * F) := by
    apply hasSum_sum
    intro d hd
    have hc : (mixedRowOfUnit u v q.val q.property.2 d).datum.c = (q.val : ℤ) := rfl
    have hdc : (mixedRowOfUnit u v q.val q.property.2 d).datum.d =
        (((d : ZMod (v * q.val)).val : ℕ) : ℤ) := rfl
    have hqr : (v : ℝ) * (mixedRowOfUnit u v q.val q.property.2 d).datum.c ≠ 0 := by
      simpa only [hc, Int.cast_natCast] using hq
    simpa only [hc, hdc, Int.cast_natCast, Nat.cast_mul, F] using
      hasSum_mixed_shifted_fourier (mixedRowOfUnit u v q.val q.property.2 d).datum hu hqr n m hφ hb hcut hy
  rw [← Finset.sum_mul, sum_mixedRowOfUnit_phase] at hh
  exact hh

end
end Erdos287.MaassPoincare
