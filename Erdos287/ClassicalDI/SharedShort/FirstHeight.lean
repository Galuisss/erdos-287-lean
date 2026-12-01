import Erdos287.ClassicalDI.SharedShort.Cost
import Erdos287.RootDistributionReduction.TypeIISharedShort.Frequency.Height

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def firstHeightModel (Q R S M : ℝ) : ℝ := Q ^ 2 * R ^ 2 * S / M + Q ^ 2

def firstHeightCoefficient (x b : ℝ) : ℝ := 20 * x ^ (typeISmoothingExponent + 2 * IntervalMean.v) * b

def actualFirstHeight (x Q R S M b : ℝ) : ℕ :=
  ⌈10 * x ^ (typeISmoothingExponent + 2 * IntervalMean.v) * b * firstHeightModel Q R S M⌉₊

/-- The two natural first-Poisson heights are retained as a sum. -/
theorem actualFirstHeight_model {x Q R S M b : ℝ}
    (hx : 1 ≤ x) (hQ : 1 ≤ Q) (hR : 0 ≤ R) (hS : 0 ≤ S) (hM : 0 < M) (hb : 1 ≤ b) :
    Q ^ 2 ≤ (actualFirstHeight x Q R S M b : ℝ) ∧
      (actualFirstHeight x Q R S M b : ℝ) ≤ firstHeightCoefficient x b * firstHeightModel Q R S M := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hp : 1 ≤ x ^ (typeISmoothingExponent + 2 * IntervalMean.v) :=
    Real.one_le_rpow hx (by norm_num [typeISmoothingExponent, IntervalMean.v])
  have hQ2 : 1 ≤ Q ^ 2 := by nlinarith
  have hmodel : Q ^ 2 ≤ firstHeightModel Q R S M := by
    unfold firstHeightModel
    have hh : 0 ≤ Q ^ 2 * R ^ 2 * S / M := by positivity
    linarith
  have hscale : 1 ≤ 10 * x ^ (typeISmoothingExponent + 2 * IntervalMean.v) * b := by
    have hh := one_le_mul_of_one_le_of_one_le hp hb
    nlinarith
  have ht : 1 ≤ 10 * x ^ (typeISmoothingExponent + 2 * IntervalMean.v) * b * firstHeightModel Q R S M :=
    one_le_mul_of_one_le_of_one_le hscale (hQ2.trans hmodel)
  constructor
  · exact ((le_mul_of_one_le_left (sq_nonneg Q) hscale).trans
      (mul_le_mul_of_nonneg_left hmodel (by positivity))).trans (Nat.le_ceil _)
  · have hh := (Nat.ceil_lt_add_one (show 0 ≤
      10 * x ^ (typeISmoothingExponent + 2 * IntervalMean.v) * b * firstHeightModel Q R S M by linarith [ht])).le
    unfold actualFirstHeight firstHeightCoefficient at *
    nlinarith

theorem firstHeightCoefficient_M0 {x b : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hb : 0 ≤ b)
    (hbX : b ≤ x ^ (20 * IntervalMean.v)) :
    firstHeightCoefficient x b ≤ x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have h20 : (20 : ℝ) ≤ x ^ IntervalMean.v :=
    (by norm_num : (20 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans
      (fixed_large_log_derivative_constant_M26 (Threshold.legacy_quarter_le hx))
  calc
    _ ≤ x ^ IntervalMean.v * x ^ (typeISmoothingExponent + 2 * IntervalMean.v) * x ^ (20 * IntervalMean.v) := by
      unfold firstHeightCoefficient
      gcongr
    _ = x ^ (typeISmoothingExponent + 23 * IntervalMean.v) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1
      (by norm_num [typeISmoothingExponent, IntervalMean.d, IntervalMean.v])

/-- The padded integer truncation covers the genuine Fourier tail height. -/
theorem frequencyHeight_le_actualFirstHeight {x Q R S M b B : ℝ}
    (hx : 1 ≤ x) (hQ : 1 ≤ Q) (hR : 0 ≤ R) (hS : 0 ≤ S) (hM : 0 < M) (hb : 1 ≤ b)
    (hB : B ≤ b * Q ^ 2 * R ^ 2 * S) :
    typeIISharedFrequencyHeight x M B ≤ (actualFirstHeight x Q R S M b : ℝ) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hQ2 : 1 ≤ Q ^ 2 := by nlinarith
  have hmax : max 1 (B / M) ≤ b * firstHeightModel Q R S M := by
    apply max_le
    · have hm : Q ^ 2 ≤ firstHeightModel Q R S M := by
        unfold firstHeightModel
        have hh : 0 ≤ Q ^ 2 * R ^ 2 * S / M := by positivity
        linarith
      exact (hQ2.trans hm).trans (le_mul_of_one_le_left ((sq_nonneg Q).trans hm) hb)
    · apply (div_le_div_of_nonneg_right hB hM.le).trans
      unfold firstHeightModel
      have hh : 0 ≤ b * Q ^ 2 := by positivity
      calc
        _ = b * (Q ^ 2 * R ^ 2 * S / M) := by ring
        _ ≤ _ := by nlinarith
  calc
    _ ≤ 10 * x ^ (typeISmoothingExponent + 2 * IntervalMean.v) * (b * firstHeightModel Q R S M) := by
      unfold typeIISharedFrequencyHeight
      change 10 * x ^ (typeISmoothingExponent + 2 * IntervalMean.v) * max 1 (B / M) ≤ _
      exact mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = 10 * x ^ (typeISmoothingExponent + 2 * IntervalMean.v) * b * firstHeightModel Q R S M := by ring
    _ ≤ _ := Nat.le_ceil _

/-- The marked-scale cutoff is monotone before taking the unchanged integer truncation. -/
theorem frequencyHeight_mono_scale {N x M B : ℝ} (hN : 0 ≤ N) (hNx : N ≤ x) :
    typeIISharedFrequencyHeight N M B ≤ typeIISharedFrequencyHeight x M B := by
  unfold typeIISharedFrequencyHeight
  apply mul_le_mul_of_nonneg_right _ ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.rpow_le_rpow hN hNx (by norm_num [typeISmoothingExponent, DITail.omega])

theorem frequencyHeight_N_le_actualFirstHeight {N x Q R S M b B : ℝ}
    (hN : 0 ≤ N) (hNx : N ≤ x) (hx : 1 ≤ x) (hQ : 1 ≤ Q)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hM : 0 < M) (hb : 1 ≤ b)
    (hB : B ≤ b * Q ^ 2 * R ^ 2 * S) :
    typeIISharedFrequencyHeight N M B ≤ (actualFirstHeight x Q R S M b : ℝ) :=
  (frequencyHeight_mono_scale hN hNx).trans
    (frequencyHeight_le_actualFirstHeight hx hQ hR hS hM hb hB)

/-- Physical long scale and ideal long scale keep their actual ratio in the padding. -/
theorem frequencyHeight_N_le_actualFirstHeight_ratio {N x Q R S Mlong Mideal b B : ℝ}
    (hN : 0 ≤ N) (hNx : N ≤ x) (hx : 1 ≤ x) (hQ : 1 ≤ Q)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hMlong : 0 < Mlong) (hMideal : 0 < Mideal)
    (hb : 1 ≤ b) (hB : B / Mlong ≤ b * Q ^ 2 * R ^ 2 * S / Mideal) :
    typeIISharedFrequencyHeight N Mlong B ≤ (actualFirstHeight x Q R S Mideal b : ℝ) := by
  have hmodel : Q ^ 2 ≤ firstHeightModel Q R S Mideal := by
    unfold firstHeightModel
    have hh : 0 ≤ Q ^ 2 * R ^ 2 * S / Mideal := by positivity
    linarith only [hh]
  have hmodel0 : 0 ≤ firstHeightModel Q R S Mideal := (sq_nonneg Q).trans hmodel
  have hQ2 : 1 ≤ Q ^ 2 := by nlinarith only [hQ]
  have hmax : max 1 (B / Mlong) ≤ b * firstHeightModel Q R S Mideal := by
    apply max_le
    · exact (hQ2.trans hmodel).trans (le_mul_of_one_le_left hmodel0 hb)
    · apply hB.trans
      unfold firstHeightModel
      calc
        b * Q ^ 2 * R ^ 2 * S / Mideal = b * (Q ^ 2 * R ^ 2 * S / Mideal) := by ring
        _ ≤ b * (Q ^ 2 * R ^ 2 * S / Mideal + Q ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg Q)) (zero_le_one.trans hb)
  apply (frequencyHeight_mono_scale hN hNx).trans
  unfold typeIISharedFrequencyHeight actualFirstHeight
  change 10 * x ^ (typeISmoothingExponent + 2 * DITail.omega) * max 1 (B / Mlong) ≤ _
  apply (mul_le_mul_of_nonneg_left hmax (by positivity)).trans
  convert Nat.le_ceil (10 * x ^ (typeISmoothingExponent + 2 * IntervalMean.v) * b * firstHeightModel Q R S Mideal) using 1
  norm_num only [IntervalMean.v, DITail.omega]
  ring

theorem firstHeight_ratio_of_factors {Q R S Mlong Mideal B b₀ b₁ : ℝ}
    (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hS : 0 ≤ S) (hMlong : 0 < Mlong)
    (hMideal : 0 < Mideal) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁)
    (hB : B ≤ b₀ * Q ^ 2 * R ^ 2 * S) (hM : Mideal ≤ b₁ * Mlong) :
    B / Mlong ≤ (b₀ * b₁) * Q ^ 2 * R ^ 2 * S / Mideal := by
  apply (div_le_div_iff₀ hMlong hMideal).mpr
  calc
    B * Mideal ≤ (b₀ * Q ^ 2 * R ^ 2 * S) * Mideal := mul_le_mul_of_nonneg_right hB hMideal.le
    _ ≤ (b₀ * Q ^ 2 * R ^ 2 * S) * (b₁ * Mlong) := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = _ := by ring

/-- The signed finite frequencies and their positive magnitudes stay in the original set. -/
theorem firstFrequency_integer_cap {N x Q R S Mlong Mideal b B : ℝ}
    (hN : 0 ≤ N) (hNx : N ≤ x) (hx : 1 ≤ x) (hQ : 1 ≤ Q)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hMlong : 0 < Mlong) (hMideal : 0 < Mideal)
    (hb : 1 ≤ b) (hB : B / Mlong ≤ b * Q ^ 2 * R ^ 2 * S / Mideal) :
    ⌊typeIISharedFrequencyHeight N Mlong B⌋₊ ≤ actualFirstHeight x Q R S Mideal b := by
  simpa only [Nat.floor_natCast] using Nat.floor_mono
    (frequencyHeight_N_le_actualFirstHeight_ratio hN hNx hx hQ hR hS hMlong hMideal hb hB)

theorem firstFrequency_positive_carrier_subset {N x Q R S Mlong Mideal b B : ℝ}
    (hN : 0 ≤ N) (hNx : N ≤ x) (hx : 1 ≤ x) (hQ : 1 ≤ Q)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hMlong : 0 < Mlong) (hMideal : 0 < Mideal)
    (hb : 1 ≤ b) (hB : B / Mlong ≤ b * Q ^ 2 * R ^ 2 * S / Mideal) :
    Finset.Icc 1 ⌊typeIISharedFrequencyHeight N Mlong B⌋₊ ⊆
      Finset.Icc 1 (actualFirstHeight x Q R S Mideal b) := by
  intro h hh
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, (Finset.mem_Icc.mp hh).2.trans
    (firstFrequency_integer_cap hN hNx hx hQ hR hS hMlong hMideal hb hB)⟩

theorem firstFrequency_signed_abs_cap {N x Q R S Mlong Mideal b B : ℝ}
    (hN : 0 ≤ N) (hNx : N ≤ x) (hx : 1 ≤ x) (hQ : 1 ≤ Q)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hMlong : 0 < Mlong) (hMideal : 0 < Mideal)
    (hb : 1 ≤ b) (hB : B / Mlong ≤ b * Q ^ 2 * R ^ 2 * S / Mideal)
    {h : ℤ} (hh : h ∈ DIPoisson.finiteFrequencies ⌊typeIISharedFrequencyHeight N Mlong B⌋₊) :
    h.natAbs ≤ actualFirstHeight x Q R S Mideal b :=
  ((DIPoisson.mem_finiteFrequencies _ _).mp hh).trans
    (firstFrequency_integer_cap hN hNx hx hQ hR hS hMlong hMideal hb hB)

/-- The genuine padded integer height also has the fixed polynomial cap required by the boxes. -/
theorem actualFirstHeight_le_cube_M0 {x Q R S M b : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hQ : 1 ≤ Q) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 1 ≤ M) (hb : 1 ≤ b) (hbX : b ≤ x ^ (20 * IntervalMean.v))
    (hQX : Q ≤ x ^ (1 / 10 : ℝ)) (hRX : R ≤ x ^ (3 / 5 : ℝ))
    (hSX : S ≤ x ^ (3 / 5 : ℝ)) :
    (actualFirstHeight x Q R S M b : ℝ) ≤ x ^ (3 : ℕ) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hm : Q ^ 2 * R ^ 2 * S / M ≤ x ^ (2 : ℝ) := by
    apply (div_le_self (by positivity : 0 ≤ Q ^ 2 * R ^ 2 * S) hM).trans
    apply (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hQ) hQX 2)
      (pow_le_pow_left₀ hR hRX 2) (sq_nonneg _) (by positivity)) hSX hS (by positivity)).trans_eq
    rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_mul_natCast hx0.le,
      ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    norm_num
  have hq : Q ^ 2 ≤ x ^ (2 : ℝ) := by
    apply (pow_le_pow_left₀ (zero_le_one.trans hQ) hQX 2).trans
    rw [← Real.rpow_mul_natCast hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hmodel : firstHeightModel Q R S M ≤ 2 * x ^ (2 : ℝ) := by
    unfold firstHeightModel
    linarith only [hm, hq]
  have htwo : (2 : ℝ) ≤ x ^ IntervalMean.v :=
    (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans
      (fixed_large_log_derivative_constant_M26 (Threshold.legacy_quarter_le hx))
  calc
    _ ≤ firstHeightCoefficient x b * firstHeightModel Q R S M :=
      (actualFirstHeight_model hx1 hQ hR hS hM0 hb).2
    _ ≤ x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) * (2 * x ^ (2 : ℝ)) :=
      mul_le_mul (firstHeightCoefficient_M0 hx (zero_le_one.trans hb) hbX) hmodel
        (by unfold firstHeightModel; positivity) (by positivity)
    _ = 2 * (x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) * x ^ (2 : ℝ)) := by ring
    _ ≤ x ^ IntervalMean.v * (x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) * x ^ (2 : ℝ)) :=
      mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = x ^ (2 + 100 * IntervalMean.d + 51 * IntervalMean.v) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 1
      ring
    _ ≤ x ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [IntervalMean.d, IntervalMean.v])
    _ = _ := Real.rpow_natCast x 3

end
end Erdos287.ClassicalDI.SharedShort
