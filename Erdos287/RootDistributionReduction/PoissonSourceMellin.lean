import Erdos287.RootDistributionReduction.PoissonMellinSource
import Erdos287.RootDistributionReduction.PoissonBlockFunctional

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped SchwartzMap FourierTransform

theorem poissonPlane_source_inverse (r : ℕ) (a Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    {x U V : ℝ} (hx : 0 < x) (hX : 1 ≤ Y * x ∧ Y * x ≤ Real.exp 2)
    (hU : U ∈ Set.Icc (1 : ℝ) 2) (hV : V ∈ Set.Icc (1 : ℝ) 2) :
    𝓕 (DICutoff.schwartzPhi r) (a * x * Real.exp ((Real.log U - Real.log V) / 2)) =
      ∫ ξ : ℂ, geometricMellinPhase ξ.im U * geometricMellinPhase (-ξ.im) V *
        (poissonMellinSource r (a / Y) Y hY ξ).physical x := by
  rw [poissonPlane_source_mellin_inverse r Y a hY hx hX hU hV]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ by
    dsimp only
    rw [poissonMellinSource_physical]
    ring

/-- The finite arithmetic block is represented by actual native LogTests,
with the original frequencies, moduli, coefficients and sign. -/
theorem poissonBlockKloostermanSum_source {ι : Type*} (Q : Finset ι) (c : ι → ℂ)
    (r : ℕ) (M : ℝ) (ε : ℤ) (h b L : ι → ℕ) [∀ t, NeZero (L t)]
    {H B C : ℝ} (hH : 0 < H) (hB : 0 < B) (hC : 0 < C)
    (hh : ∀ t ∈ Q, H ≤ (h t : ℝ) ∧ (h t : ℝ) ≤ 2 * H)
    (hb : ∀ t ∈ Q, B ≤ (b t : ℝ) ∧ (b t : ℝ) ≤ 2 * B)
    (hL : ∀ t ∈ Q, C ≤ (L t : ℝ) ∧ (L t : ℝ) ≤ 2 * C)
    (hY : 100 * Real.exp 3 ≤ poissonBlockY H B C) :
    poissonBlockKloostermanSum Q c r M ε h b L =
      (M : ℂ) * ∫ ξ : ℂ, ∑ t ∈ Q,
        (c t * geometricMellinPhase ξ.im ((h t : ℝ) / H)) *
          geometricMellinPhase (-ξ.im) ((b t : ℝ) / B) *
            ((1 / (L t : ℂ)) * Kloosterman.sum (L t)
              (ε * (h t : ZMod (L t))) (b t : ZMod (L t))) *
              (poissonMellinSource r
                (poissonBlockFrequency (M * ε) H B / poissonBlockY H B C)
                  (poissonBlockY H B C) hY ξ).physical
                    (4 * Real.pi * Real.sqrt ((h t : ℝ) * b t) / (L t : ℝ)) := by
  rw [poissonBlockKloostermanSum_mellin Q c r M ε h b L hH hB hC hh hb hL hY]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ by
    dsimp only
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    rw [poissonMellinSource_physical]
    ring

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem poissonBlock_natural_frequency {M H B C : ℝ} (hM : 0 < M)
    (hH : 0 < H) (hB : 0 < B) (hC : 0 < C) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    |poissonBlockFrequency (M * ε) H B / poissonBlockY H B C| = H / (2 * C / M) := by
  have hεR : |(ε : ℝ)| = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [poissonBlockFrequency_div_Y hH hB hC]
  simp only [abs_div, abs_mul, abs_of_pos hM, abs_of_pos hH, hεR,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * C), mul_one]
  field_simp

/-- Full-frequency source (6) on the actual geometric block. The natural
length 2C/M is kept as a positive real, with no lower cutoff at one. -/
theorem poissonBlockSource_natural_budget_M26 {N M H B C : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M)
    (hH : 0 < H) (hB : 0 < B) (hC : 0 < C) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hY : 100 * Real.exp 3 ≤ poissonBlockY H B C) (ξ : ℂ) :
    BesselTransform.derivativeBudget
      (poissonMellinSource DICutoff.order
        (poissonBlockFrequency (M * ε) H B / poissonBlockY H B C)
          (poissonBlockY H B C) hY ξ) ≤
      N ^ (40 * DITail.omega) * min 1 (((2 * C / M) / H) ^ 2) /
        ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2)) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hP₀ : 0 < 2 * C / M := div_pos (by positivity) hM
  apply (poissonMellinSource_derivativeBudget_M26 hN hY ξ).trans
  rw [poissonBlock_natural_frequency hM hH hB hC ε hε]
  have hg := natural_frequency_gain_le hP₀ hH
  rw [abs_of_pos (div_pos hH hP₀)] at hg
  calc
    _ = (N ^ (40 * DITail.omega) * ((1 + H / (2 * C / M)) ^ 2)⁻¹) /
        ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg (by positivity)) (by positivity)

end

end Erdos287.PairPrimeMoment
