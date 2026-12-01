module

public import Erdos287.HolomorphicPoincare.MixedRowUnfolding
public import Erdos287.MaassPoincare.MixedFiniteModuli

/-! All units and all integer translates in a genuine mixed holomorphic modulus block. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspNormalizer
open scoped MatrixGroups

set_option backward.isDefEq.respectTransparency false

theorem hasSum_mixed_holomorphic_modulusBlock {u v : ℕ} (hu : 0 < u) (q : MixedModulus u v)
    {w : ℕ} (hw : 1 ≤ w) (n : ℕ) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℤ => ∑ d : (ZMod (v * q.val))ˣ,
      fourierCoefficient (realHolomorphicTerm w n
        ((((mixedRowOfUnit u v q.val q.property.2 d).datum).rightShift k).element hu)) m hy)
      (mixedKloostermanSum q n m * ∫ t : ℝ,
        geometricKernel w n m (mixedRealModulus q) (mixedRealModulus_ne_zero hu q) hy t) := by
  have hq : (v : ℝ) * q.val ≠ 0 := by
    rw [← Nat.cast_mul]
    exact_mod_cast q.property.1.ne'
  let F := ∫ t : ℝ, geometricKernel w n m (mixedRealModulus q) (mixedRealModulus_ne_zero hu q) hy t
  have hh : HasSum (fun k : ℤ => ∑ d : (ZMod (v * q.val))ˣ,
      fourierCoefficient (realHolomorphicTerm w n
        ((((mixedRowOfUnit u v q.val q.property.2 d).datum).rightShift k).element hu)) m hy)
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
    simpa only [hc, hdc, Int.cast_natCast, Nat.cast_mul, F, mixedRealModulus] using
      hasSum_mixed_holomorphic_shifted_fourier (mixedRowOfUnit u v q.val q.property.2 d).datum
        hu hqr hw n m hy
  rw [← Finset.sum_mul, sum_mixedRowOfUnit_phase] at hh
  exact hh

end
end Erdos287.HolomorphicPoincare
