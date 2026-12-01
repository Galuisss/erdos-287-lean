import Erdos287.ClassicalDI.SharedShort.NativeScales.LabelBounds
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.Context
import Erdos287.ClassicalDI.SharedShort.FixedGeometry
import Erdos287.ClassicalDI.SharedShort.RegionGeometry

namespace Erdos287.ClassicalDI.SharedShort.NativeScales
noncomputable section
open Finset PairPrimeMoment Payment Mobius.Transport
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  Dispersion.actualDensityLabels retainedAuxiliaryRoots
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x : ℝ} {Aux WF : Finset ℕ}

 theorem cutoff_expanded_period_M0
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (a m S d dL dR ell : ℕ)
    (hd : (d : ℝ) ≤ x ^ IntervalMean.v) (hsplit : dL * dR = d)
    (p : Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1)
    (hp : p ∈ cutoffLabelPairs hN a m S x ell) :
    (Native.actualSharedLabelExpandedClassPeriod p.1 p.2 dL dR : ℝ) ≤ expandedCap A e x a := by
  have hs := (mem_filter.mp (mem_filter.mp hp).1).2
  have hraw := expanded_period_upper hN a m S p.1 p.2 hs.1 hs.2 d dL dR hsplit
  have hg := cutoffLabelPairs_overlap hx hN a m S ell p hp
  have h4 : (4 : ℝ) ≤ x ^ IntervalMean.v := fixed_constant_M0 hx (by norm_num)
  have hx0 := Threshold.pos_of_quarter_le hx
  have hsmall : 4 * (Native.actualSharedLabelOverlap p.1 p.2 : ℝ) * d ≤ x ^ (5 * IntervalMean.v) := by
    calc
      _ ≤ x ^ IntervalMean.v * x ^ IntervalMean.v * x ^ IntervalMean.v := by gcongr
      _ = x ^ (3 * IntervalMean.v) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (x_one_le hx) (by norm_num [IntervalMean.v])
  have hh := mul_le_mul_of_nonneg_right hsmall
    (show 0 ≤ ((A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℕ) : ℝ) *
      ((2 : ℝ) ^ a) ^ 2 by positivity)
  unfold expandedCap
  nlinarith only [hraw, hh]

 theorem cutoff_period_cube_M0
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (a m S d ell : ℕ) (hS : 0 < S)
    {θ ξ ν ρ : ℝ} (hr : TypeIIRegion θ ξ ν ρ)
    (hQ : (2 : ℝ) ^ a = x ^ θ) (hR : (2 : ℝ) ^ m / S = x ^ ρ)
    (hd : (d : ℝ) ≤ x ^ IntervalMean.v)
    (p : Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1)
    (hp : p ∈ cutoffLabelPairs hN a m S x ell) :
    (d * Native.actualSharedLabelStaticPeriod p.1 p.2 1 : ℕ) ≤ x ^ (3 : ℕ) := by
  have hs := (mem_filter.mp (mem_filter.mp hp).1).2
  have hraw := label_period_upper hN a m S hS p.1 p.2 hs.1 hs.2
  have hF0 : (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) ≤ nativeFixedModulus A e := by
    unfold nativeFixedModulus
    exact_mod_cast Nat.le_mul_of_pos_left (Dispersion.zeroModeFixedModulus A (e (.inl 0)))
      (A.primeSlopes_pos (e (.inl 1)))
  have hF := hF0.trans (nativeFixedModulus_M0 A e hD hx)
  have hc : (Native.actualSharedLabelStaticPeriod p.1 p.2 1 : ℝ) ≤
      16 * x ^ IntervalMean.v * ((2 : ℝ) ^ a) ^ 2 * ((2 : ℝ) ^ m / S) ^ 2 := by
    apply hraw.trans
    gcongr
  have h16 : (16 : ℝ) ≤ x ^ IntervalMean.v := fixed_constant_M0 hx (by norm_num)
  have hx0 := Threshold.pos_of_quarter_le hx
  obtain ⟨_, hθ, _, _, _, hρ, _, _, _, _, _⟩ := typeII_native_margins hr
  have he : 3 * IntervalMean.v + 2 * θ + 2 * ρ ≤ 3 := by
    norm_num [IntervalMean.v]
    linarith only [hθ, hρ]
  calc
    _ = (d : ℝ) * (Native.actualSharedLabelStaticPeriod p.1 p.2 1 : ℝ) := by simp only [Nat.cast_mul]
    _ ≤ x ^ IntervalMean.v * (16 * x ^ IntervalMean.v * ((2 : ℝ) ^ a) ^ 2 * ((2 : ℝ) ^ m / S) ^ 2) :=
      mul_le_mul hd hc (Nat.cast_nonneg _) (by positivity)
    _ ≤ x ^ IntervalMean.v * (x ^ IntervalMean.v * x ^ IntervalMean.v * ((2 : ℝ) ^ a) ^ 2 * ((2 : ℝ) ^ m / S) ^ 2) := by
      gcongr
    _ = x ^ (3 * IntervalMean.v + 2 * θ + 2 * ρ) := by
      rw [hQ, hR]
      simp only [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
      congr 1; ring
    _ ≤ x ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (x_one_le hx) he
    _ = _ := by norm_num

end
end Erdos287.ClassicalDI.SharedShort.NativeScales
