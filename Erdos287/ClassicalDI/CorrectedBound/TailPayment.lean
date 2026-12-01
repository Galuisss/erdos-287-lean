import Erdos287.ClassicalDI.CorrectedBound.Truncation
import Erdos287.ClassicalDI.Threshold.LegacyPayments

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset PairPrimeMoment
open scoped SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order ClassicalDI.M0 ClassicalDI.sieveDimension

theorem cubic_completionHeight {x : ℝ} (hx : 0 < x) (V C D : ℝ) :
    completionHeight (spectralLoss / 3) (x ^ 3) V C D =
      completionHeight spectralLoss x V C D := by
  have hp : (x ^ (3 : ℕ)) ^ (spectralLoss / 3) = x ^ spectralLoss := by
    rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx.le]
    congr 1
    ring
  unfold completionHeight
  rw [hp]

theorem cubic_tail_power {x : ℝ} (hx : 0 < x) (r : ℕ) :
    (x ^ (3 : ℕ)) ^ (6 - spectralLoss / 3 * r) =
      x ^ (18 - spectralLoss * r) := by
  rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx.le]
  congr 1
  push_cast
  ring

/-- The closed M0 pays the full 10^20-derivative tail of the original finite DI block. -/
theorem rounded_tail_M0 {x D C U V W : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hWX : W ≤ x ^ (3 : ℕ))
    (Us Vs Cs : Finset ℕ+) (F : Finset ℤ)
    (hUs : ∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * V)
    (hCs : ∀ c ∈ Cs, ((c : ℕ) : ℝ) ≤ 5 * C)
    (hF : (F.card : ℝ) ≤ 2 * W) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖DIPoisson.blockCount (DICutoff.schwartzPhi DICutoff.order)
        (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F Cs B -
      ∑ h ∈ DIPoisson.finiteFrequencies
        (secondHRoundHeight (completionHeight spectralLoss x V C D)),
        DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
          (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F Cs B h‖ ≤
      x ^ (-90 : ℝ) * Real.sqrt (DITail.coefficientMass Us Vs F B) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 : 1 ≤ x := by
    have hv := Threshold.one_le_log_of_quarter_le hx
    exact hv.trans (Real.log_le_self hx0.le)
  have hraw := rounded_physical_tail_bound DICutoff.order
    (by norm_num [DICutoff.order] : 2 ≤ DICutoff.order)
    (by norm_num [spectralLoss] : 0 ≤ spectralLoss / 3)
    (by norm_num [spectralLoss] : spectralLoss / 3 ≤ 1)
    (one_le_pow₀ hx1 : 1 ≤ x ^ (3 : ℕ))
    hD hDX hC hCX hUX hVX hWX Us Vs Cs F hUs hVs hCs hF B
  rw [cubic_completionHeight hx0, cubic_tail_power hx0] at hraw
  have hpay := Threshold.cutoff_cubic_tail_payment hx
    (j := DICutoff.order) (by norm_num [DICutoff.order]) (by norm_num [DICutoff.order])
  have hpay' :
      100000 * (16 * (DICutoff.order + 1 : ℝ)) ^ DICutoff.order *
        x ^ (18 - spectralLoss * DICutoff.order) ≤ x ^ (-90 : ℝ) := by
    simpa only [show (10 : ℝ) ^ 5 = 100000 by norm_num] using hpay
  exact hraw.trans (mul_le_mul_of_nonneg_right hpay' (Real.sqrt_nonneg _))

end

end Erdos287.ClassicalDI.CorrectedBound
