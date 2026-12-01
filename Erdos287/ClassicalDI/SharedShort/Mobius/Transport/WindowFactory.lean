import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.Context
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.NodeGeometry
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.HeightGeometry
import Erdos287.ClassicalDI.SharedShort.FixedGeometry

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open Finset PairPrimeMoment Payment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- Raw physical lengths and the actual two-height truncation metadata. -/
structure WindowInputs (N x : ℝ) (auxBlock mainBlock S V H Y : ℕ) where
  θ : ℝ
  ξ : ℝ
  ν : ℝ
  ρ : ℝ
  region : TypeIIRegion θ ξ ν ρ
  N_le_x : N ≤ x
  x_upper : x ≤ N ^ (1 + 2 * IntervalMean.v)
  S_pos : 0 < S
  V_pos : 0 < V
  Q_power : (2 : ℝ) ^ auxBlock = x ^ θ
  R_power : (2 : ℝ) ^ mainBlock / S = x ^ ρ
  S_power : (S : ℝ) = x ^ (ξ - ρ)
  short_lower : Real.exp (Real.log N / 15) ≤ V
  short_upper : (V : ℝ) ≤ Real.exp (Real.log N / 3)
  short_separation : (S : ℝ) ≤ (V : ℝ) * N ^ (-(1 / (2 * (10 : ℝ) ^ 10)))
  height_lower : ((2 : ℝ) ^ auxBlock) ^ 2 ≤ Y
  height_upper : (Y : ℝ) ≤ x ^ (3 : ℕ)
  frequency_cap : H ≤ Y
  height_model : (Y : ℝ) ≤ x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) *
    firstHeightModel (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x / x ^ ν)

namespace WindowInputs
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x : ℝ} {Aux WF : Finset ℕ}
  {auxBlock mainBlock S V H Y : ℕ}

/-- Actual HB/WF lengths construct every native class window, including all cutoff divisors. -/
def window (g : WindowInputs N x auxBlock mainBlock S V H Y)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (d : ℕ) (hd : d ∈ Icc 1 (gcdBound x)) (dL ell : ℕ+)
    (hdL : (dL : ℕ) ∈ d.divisors) (hell : (ell : ℕ) ∈ Icc 1 (cutoffBound x * cutoffBound x))
    (negative : Bool) :
    ActualClassWindow A e x mainBlock S (2 ^ auxBlock) (sharedCommonReducedScale V d) Y
      (sharedCommonReducedScale V d / S) ell (Ico (2 ^ auxBlock) (2 * 2 ^ auxBlock))
      (reducedAnnulus V d) (Icc 1 H) dL (rightDivisor d dL)
      (signedUnit negative * Native.actualSharedIntegerMain A e) := by
  have hx := hN.trans g.N_le_x
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  obtain ⟨hθ0, hθ1, hν0, hν1, hρ0, hρ1, hs0, hs1, hgap, hm2, hm1⟩ := typeII_native_margins g.region
  have hn := reducedScale_native_window_M0 hN g.N_le_x g.x_upper V d g.short_lower g.short_upper hd
  have hF := (nativeFixedModulus_M0 A e hD hN).trans
    (Real.rpow_le_rpow hN0.le g.N_le_x (by norm_num [IntervalMean.v]))
  have hsplit : (dL : ℕ) * (rightDivisor d dL : ℕ) = d := by
    rw [rightDivisor_coe d dL (mem_Icc.mp hd).1 hdL]
    exact Nat.mul_div_cancel' (Nat.mem_divisors.mp hdL).1
  refine {
    F_pos := Nat.mul_pos (A.primeSlopes_pos _) (Dispersion.zeroModeFixedModulus_pos A _)
    dL_pos := dL.pos
    dR_pos := (rightDivisor d dL).pos
    ell_pos := ell.pos
    Q_pos := Nat.two_pow_pos auxBlock
    Kt_pos := reducedScale_gap_pos_M0 hN g.N_le_x g.x_upper V S d g.S_pos g.short_separation hd
    S_pos := g.S_pos
    F_small := ?_
    dilation_small := ?_
    Q_upper := ?_
    V_lower := hn.1
    V_upper := hn.2
    R_lower := ?_
    R_upper := ?_
    Y_upper := g.height_upper
    S_upper := ?_
    QY := ?_
    KtS := Nat.cast_div_le
    strong := ?_
    Qs_window := Subset.refl _
    Ns_window := Subset.refl _
    Hs_window := ?_
    frequency_ne := ?_
    frequency_abs := ?_ }
  · simpa only [nativeFixedModulus] using hF
  · rw [hsplit]
    exact gcdBound_power_M0 hx (mem_Icc.mp hd).2
  · simpa only [Nat.cast_pow, Nat.cast_ofNat, g.Q_power] using Real.rpow_le_rpow_of_exponent_le hx1 hθ1
  · rw [g.R_power]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hρ0.le
  · rw [g.R_power]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hρ1.le
  · rw [g.S_power, ← Real.rpow_natCast x 3]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (hs1.le.trans (by norm_num))
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using g.height_lower
  · simpa only [Nat.cast_pow, Nat.cast_ofNat, g.Q_power, g.S_power] using firstHeight_strong_M0 hx g.region g.height_model
  · intro h hh
    exact mem_Icc.mpr ⟨(mem_Icc.mp hh).1, (mem_Icc.mp hh).2.trans g.frequency_cap⟩
  · cases negative <;> simp only [signedUnit, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, neg_ne_zero]
    all_goals exact native_main_ne_zero A e
  · have hsign : (signedUnit negative).natAbs = 1 := by cases negative <;> simp [signedUnit]
    simpa only [nativeFixedModulus, Nat.cast_mul] using native_main_frequency_bound A e hsign

/-- Completion uses the explicit first interval-Fourier modulus. -/
theorem node_fourier (g : WindowInputs N x auxBlock mainBlock S V H Y)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (d : ℕ) (hd : d ∈ Icc 1 (gcdBound x)) :
    ∀ k ∈ reducedAnnulus V d, k < firstCompletionModulus x := by
  have hx := hN.trans g.N_le_x
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hx2 : (2 : ℝ) ≤ x := (by norm_num : (2 : ℝ) ≤ 10 ^ 30).trans
    (Erdos287.FactorableUpper.encoding_scale_large_M26 (Threshold.legacy_quarter_le hx))
  have hn := (reducedScale_native_window_M0 hN g.N_le_x g.x_upper V d g.short_lower g.short_upper hd).2
  have hnx : (sharedCommonReducedScale V d : ℝ) ≤ x :=
    hn.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 3 : ℝ) ≤ 1))
  intro k hk
  apply lt_firstCompletionModulus
  have hk' : (k : ℝ) < 2 * sharedCommonReducedScale V d := by exact_mod_cast (mem_Ico.mp hk).2
  have hxpow : (2 : ℝ) ≤ x ^ 2 := by nlinarith
  have hxx : 2 * x ≤ x ^ (3 : ℕ) := by
    have hh := mul_le_mul_of_nonneg_left hxpow hx0.le
    nlinarith
  exact hk'.le.trans ((mul_le_mul_of_nonneg_left hnx (by norm_num)).trans hxx)

/-- The actual first main-band and reduced-column caps lie below the marked cubic bound. -/
theorem node_main_cap (g : WindowInputs N x auxBlock mainBlock S V H Y)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (d : ℕ) (hd : d ∈ Icc 1 (gcdBound x)) :
    4 * ((2 : ℝ) ^ mainBlock / S) * sharedCommonReducedScale V d ≤ N ^ (3 : ℕ) := by
  have hx := hN.trans g.N_le_x
  have hx0 := Threshold.pos_of_quarter_le hx
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have h4 : (4 : ℝ) ≤ x ^ IntervalMean.v :=
    (by norm_num : (4 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans
      (fixed_large_log_derivative_constant_M26 (Threshold.legacy_quarter_le hx))
  have hm := typeII_native_margins g.region
  have hR : (2 : ℝ) ^ mainBlock / S ≤ x ^ (27 / 50 : ℝ) := by
    rw [g.R_power]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hm.2.2.2.2.2.1.le
  have hV := (reducedScale_native_window_M0 hN g.N_le_x g.x_upper V d g.short_lower g.short_upper hd).2
  calc
    _ ≤ x ^ IntervalMean.v * x ^ (27 / 50 : ℝ) * x ^ (1 / 3 : ℝ) := by gcongr
    _ = x ^ (IntervalMean.v + (27 / 50 : ℝ) + (1 / 3 : ℝ)) := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [IntervalMean.v])
    _ = x := Real.rpow_one x
    _ ≤ N ^ (1 + 2 * IntervalMean.v) := g.x_upper
    _ ≤ N ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast N 3]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [IntervalMean.v])

end WindowInputs
end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
