import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.Source
import Erdos287.RootDistributionReduction.ModerateTypeI.LogProfileFourier
import Mathlib.MeasureTheory.Integral.Prod

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap FourierTransform

theorem logPhasePair_weight12 (s t : ℝ) :
    (1 + |2 * Real.pi * (s - t)|) ^ (12 : ℕ) ≤
      (8 : ℝ) ^ (12 : ℕ) * (1 + |s|) ^ (12 : ℕ) * (1 + |t|) ^ (12 : ℕ) := by
  have hπ : |2 * Real.pi| ≤ 8 := by rw [abs_of_nonneg (by positivity)]; linarith [Real.pi_lt_four]
  have hst := abs_sub s t
  have hh : 1 + |2 * Real.pi * (s - t)| ≤ 8 * (1 + |s|) * (1 + |t|) := by
    rw [abs_mul]
    have hp := mul_le_mul hπ hst (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 8)
    nlinarith [mul_nonneg (abs_nonneg s) (abs_nonneg t)]
  simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hh 12

set_option backward.isDefEq.respectTransparency false in
theorem schwartz_weighted12_integrable (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ (12 : ℕ) * ‖g t‖) := by
  have hg : Integrable (fun t : ℝ ↦ (2 : ℝ) ^ (12 : ℕ) *
      (‖g t‖ + |t| ^ (12 : ℕ) * ‖g t‖)) := by
    convert (g.integrable.norm.add (g.integrable_pow_mul volume 12)).const_mul
      ((2 : ℝ) ^ (12 : ℕ)) using 1
  apply hg.mono' (by fun_prop)
  exact Filter.Eventually.of_forall fun t ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hp : (1 + |t|) ^ (12 : ℕ) ≤ (2 : ℝ) ^ (12 : ℕ) * (1 + |t| ^ (12 : ℕ)) := by
      by_cases ht : |t| ≤ 1
      · have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |t|) (show 1 + |t| ≤ 2 by linarith) 12
        nlinarith [pow_nonneg (abs_nonneg t) 12]
      · have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |t|)
          (show 1 + |t| ≤ 2 * |t| by linarith [lt_of_not_ge ht]) 12
        rw [mul_pow] at hpow
        linarith
    have hh := mul_le_mul_of_nonneg_right hp (norm_nonneg (g t))
    nlinarith only [hh]

def mellinPairWeight (g : 𝓢(ℝ, ℂ)) (s t : ℝ) : ℝ :=
  ‖(𝓕 g) s‖ * ‖(𝓕 g) t‖ * (1 + |2 * Real.pi * (s - t)|) ^ (12 : ℕ)

theorem mellinPairWeight_le (g : 𝓢(ℝ, ℂ)) (s t : ℝ) :
    mellinPairWeight g s t ≤ (8 : ℝ) ^ (12 : ℕ) *
      (((1 + |s|) ^ (12 : ℕ) * ‖(𝓕 g) s‖) * ((1 + |t|) ^ (12 : ℕ) * ‖(𝓕 g) t‖)) := by
  have h := mul_le_mul_of_nonneg_left (logPhasePair_weight12 s t)
    (mul_nonneg (norm_nonneg ((𝓕 g) s)) (norm_nonneg ((𝓕 g) t)))
  dsimp only [mellinPairWeight]
  nlinarith only [h]

theorem mellinPairWeight_integrable (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun p : ℝ × ℝ ↦ mellinPairWeight g p.1 p.2) (volume.prod volume) := by
  have hw := schwartz_weighted12_integrable (𝓕 g)
  apply ((hw.mul_prod hw).const_mul ((8 : ℝ) ^ (12 : ℕ))).mono' (by unfold mellinPairWeight; fun_prop)
  exact Filter.Eventually.of_forall fun p ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold mellinPairWeight; positivity)]
    exact mellinPairWeight_le g p.1 p.2

theorem mellinPairWeight_integral_le (g : 𝓢(ℝ, ℂ)) :
    (∫ s : ℝ, ∫ t : ℝ, mellinPairWeight g s t) ≤ (8 : ℝ) ^ (12 : ℕ) *
      (∫ t : ℝ, (1 + |t|) ^ (12 : ℕ) * ‖(𝓕 g) t‖) ^ 2 := by
  have hw := schwartz_weighted12_integrable (𝓕 g)
  rw [← integral_prod _ (mellinPairWeight_integrable g)]
  calc
    _ ≤ ∫ p : ℝ × ℝ, (8 : ℝ) ^ (12 : ℕ) *
        (((1 + |p.1|) ^ (12 : ℕ) * ‖(𝓕 g) p.1‖) * ((1 + |p.2|) ^ (12 : ℕ) * ‖(𝓕 g) p.2‖))
          ∂(volume.prod volume) := by
      apply integral_mono (mellinPairWeight_integrable g) ((hw.mul_prod hw).const_mul _)
      intro p
      exact mellinPairWeight_le g p.1 p.2
    _ = _ := by
      rw [integral_const_mul, pow_two]
      congr 1
      exact integral_prod_mul (μ := volume) (ν := volume) (fun t : ℝ ↦ (1 + |t|) ^ (12 : ℕ) * ‖(𝓕 g) t‖)
        (fun t : ℝ ↦ (1 + |t|) ^ (12 : ℕ) * ‖(𝓕 g) t‖)

attribute [local irreducible] sieveDimension M26 DICutoff.order

/-- Both genuine product-window Fourier densities pay the complete, untruncated Mellin twist. -/
theorem actualLogWindow_pair_twist_mass_M26 {N L R : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (Y : ℕ) (hY : 0 < Y) (hL : 0 < L) (hR : 0 < R)
    (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRY : R ≤ 2 * Y) :
    (∫ s : ℝ, ∫ t : ℝ, mellinPairWeight (typeILogWindowSchwartz DICutoff.order
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := Y) hY) hL hR) s t) ≤
      N ^ (28 * typeISmoothingExponent + 5 * DITail.omega) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hC : (8 : ℝ) ^ (12 : ℕ) ≤ N ^ DITail.omega :=
    (by norm_num : (8 : ℝ) ^ (12 : ℕ) ≤ 10 ^ 256).trans (fixed_plane_derivative_constant_M26 hN)
  have hw := typeILogWindowSchwartz_fourier_weighted12_l1_M26 hN Y hY hL hR hLR hratio hRY
  apply (mellinPairWeight_integral_le _).trans
  calc
    _ ≤ N ^ DITail.omega * (N ^ (14 * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18)) ^ 2 :=
      mul_le_mul hC (pow_le_pow_left₀ (integral_nonneg fun t ↦ by positivity) hw 2) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0]
      congr 1
      norm_num [DITail.omega]
      ring

end

end Erdos287.PairPrimeMoment
