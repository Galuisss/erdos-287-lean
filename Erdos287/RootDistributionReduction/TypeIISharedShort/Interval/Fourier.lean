import Erdos287.RootDistributionReduction.TypeIISharedShort.Interval.Clipped
import Erdos287.RootDistributionReduction.MovingWindowFourier
import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.NormalizeScalar

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset FactorableUpper

variable {q : ℕ} [NeZero q]

def typeIISharedIntervalCoefficient (q : ℕ) [NeZero q] (A B : ℤ) (m : ZMod q) : ℂ :=
  intervalCoefficient q ((typeIISharedClip q A : ℕ) : ℤ)
    (typeIISharedClip q B - typeIISharedClip q A) m

theorem typeIISharedIntervalCoefficient_le (A B : ℤ) (m : ZMod q) :
    ‖typeIISharedIntervalCoefficient q A B m‖ ≤ intervalFrequencyEnvelope q (-m) := by
  apply intervalCoefficient_le_envelope
  exact (Nat.sub_le _ _).trans (typeIISharedClip_le q B)

theorem typeIIShared_interval_fourier (A B : ℤ) {n : ℕ} (hn : n < q) :
    (if A ≤ (n : ℤ) ∧ (n : ℤ) < B then (1 : ℂ) else 0) =
      ∑ m : ZMod q, typeIISharedIntervalCoefficient q A B m * ZMod.stdAddChar (m * (n : ZMod q)) := by
  classical
  have hc := intervalCount_eq_ite (q := q) (typeIISharedClip q A)
    (typeIISharedClip q B - typeIISharedClip q A) (typeIISharedClip_length q A B) (n : ZMod q)
  rw [ZMod.val_natCast_of_lt hn] at hc
  have hp : (typeIISharedClip q A ≤ n ∧
      n < typeIISharedClip q A + (typeIISharedClip q B - typeIISharedClip q A)) ↔
      A ≤ (n : ℤ) ∧ (n : ℤ) < B := by
    rw [typeIISharedClip_interval hn A B]
    omega
  simp only [hp] at hc
  rw [← hc, intervalCount_fourier]
  rfl

theorem typeIIShared_interval_row_fourier (N : Finset ℕ) (β F : ℕ → ℂ)
    (A B : ℤ) (hN : ∀ n ∈ N, n < q) :
    (∑ n ∈ N, if A ≤ (n : ℤ) ∧ (n : ℤ) < B then β n * F n else 0) =
      ∑ m : ZMod q, typeIISharedIntervalCoefficient q A B m *
        ∑ n ∈ N, (β n * ZMod.stdAddChar (m * (n : ZMod q))) * F n := by
  classical
  calc
    _ = ∑ n ∈ N, (β n * F n) *
        (∑ m : ZMod q, typeIISharedIntervalCoefficient q A B m * ZMod.stdAddChar (m * (n : ZMod q))) := by
      apply sum_congr rfl
      intro n hn
      rw [← typeIIShared_interval_fourier A B (hN n hn)]
      split_ifs <;> simp only [mul_one, mul_zero]
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      ring

theorem typeIIShared_interval_row_sq_le (N : Finset ℕ) (β F : ℕ → ℂ)
    (A B : ℤ) (hN : ∀ n ∈ N, n < q) :
    ‖∑ n ∈ N, if A ≤ (n : ℤ) ∧ (n : ℤ) < B then β n * F n else 0‖ ^ 2 ≤
      (3 + 2 * Real.log q) * ∑ m : ZMod q, intervalFrequencyEnvelope q (-m) *
        ‖∑ n ∈ N, (β n * ZMod.stdAddChar (m * (n : ZMod q))) * F n‖ ^ 2 := by
  rw [typeIIShared_interval_row_fourier N β F A B hN]
  apply (weighted_complex_sum_sq_le univ _ _ (fun m => intervalFrequencyEnvelope q (-m))
    (fun m _ => typeIISharedIntervalCoefficient_le A B m)).trans
  exact mul_le_mul_of_nonneg_right neg_intervalFrequencyEnvelope_l1
    (sum_nonneg fun m hm => mul_nonneg (intervalFrequencyEnvelope_nonneg _) (sq_nonneg _))

def typeIISharedIntervalAmplitude (q : ℕ) [NeZero q] (A B : ℤ) (m : ZMod q) : ℂ :=
  typeIISharedIntervalCoefficient q A B m / (intervalFrequencyEnvelope q (-m) : ℂ)

theorem typeIISharedIntervalAmplitude_norm (A B : ℤ) (m : ZMod q) :
    ‖typeIISharedIntervalAmplitude q A B m‖ ≤ 1 :=
  typeIIShared_normalize_norm _ _ (intervalFrequencyEnvelope_nonneg _) (typeIISharedIntervalCoefficient_le A B m)

theorem typeIISharedIntervalCoefficient_factor (A B : ℤ) (m : ZMod q) :
    typeIISharedIntervalCoefficient q A B m = (intervalFrequencyEnvelope q (-m) : ℂ) *
      typeIISharedIntervalAmplitude q A B m :=
  typeIIShared_normalize_factor _ _ (intervalFrequencyEnvelope_nonneg _) (typeIISharedIntervalCoefficient_le A B m)

end
end Erdos287.PairPrimeMoment
