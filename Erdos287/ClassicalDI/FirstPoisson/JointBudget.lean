import Erdos287.ClassicalDI.FirstPoisson.WindowBudget
import Erdos287.ClassicalDI.FirstPoisson.Transition

namespace Erdos287.ClassicalDI.FirstPoisson

noncomputable section
open MeasureTheory
open Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

theorem logPhasePair_weight (w : ℕ) (s t : ℝ) :
    (1 + |2 * Real.pi * (s - t)|) ^ w ≤
      (8 : ℝ) ^ w * (1 + |s|) ^ w * (1 + |t|) ^ w := by
  have hπ : |2 * Real.pi| ≤ 8 := by rw [abs_of_nonneg (by positivity)]; linarith [Real.pi_lt_four]
  have hst := abs_sub s t
  have hh : 1 + |2 * Real.pi * (s - t)| ≤ 8 * (1 + |s|) * (1 + |t|) := by
    rw [abs_mul]
    have hp := mul_le_mul hπ hst (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 8)
    nlinarith [mul_nonneg (abs_nonneg s) (abs_nonneg t)]
  simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hh w

def jointWeight (w : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) (s t : ℝ) : ℝ :=
  ‖(𝓕 g₁) s‖ * ‖(𝓕 g₂) t‖ * (1 + |2 * Real.pi * (s - t)|) ^ w

theorem jointWeight_le (w : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) (s t : ℝ) :
    jointWeight w g₁ g₂ s t ≤ (8 : ℝ) ^ w *
      (((1 + |s|) ^ w * ‖(𝓕 g₁) s‖) * ((1 + |t|) ^ w * ‖(𝓕 g₂) t‖)) := by
  have h := mul_le_mul_of_nonneg_left (logPhasePair_weight w s t)
    (mul_nonneg (norm_nonneg ((𝓕 g₁) s)) (norm_nonneg ((𝓕 g₂) t)))
  dsimp only [jointWeight]
  nlinarith only [h]

theorem jointWeight_integrable (w : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) :
    Integrable (fun p : ℝ × ℝ ↦ jointWeight w g₁ g₂ p.1 p.2) (volume.prod volume) := by
  have hw₁ := fourier_weighted_integrable g₁ w
  have hw₂ := fourier_weighted_integrable g₂ w
  apply ((hw₁.mul_prod hw₂).const_mul ((8 : ℝ) ^ w)).mono'
    (by unfold jointWeight; fun_prop)
  exact Filter.Eventually.of_forall fun p ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold jointWeight; positivity)]
    exact jointWeight_le w g₁ g₂ p.1 p.2

theorem jointWeight_integral_le (w : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) :
    (∫ s : ℝ, ∫ t : ℝ, jointWeight w g₁ g₂ s t) ≤ (8 : ℝ) ^ w *
      (∫ t : ℝ, (1 + |t|) ^ w * ‖(𝓕 g₁) t‖) *
      (∫ t : ℝ, (1 + |t|) ^ w * ‖(𝓕 g₂) t‖) := by
  have hw₁ := fourier_weighted_integrable g₁ w
  have hw₂ := fourier_weighted_integrable g₂ w
  rw [← integral_prod _ (jointWeight_integrable w g₁ g₂)]
  calc
    _ ≤ ∫ p : ℝ × ℝ, (8 : ℝ) ^ w *
        (((1 + |p.1|) ^ w * ‖(𝓕 g₁) p.1‖) * ((1 + |p.2|) ^ w * ‖(𝓕 g₂) p.2‖))
          ∂(volume.prod volume) := by
      apply integral_mono (jointWeight_integrable w g₁ g₂) ((hw₁.mul_prod hw₂).const_mul _)
      intro p
      exact jointWeight_le w g₁ g₂ p.1 p.2
    _ = _ := by
      rw [integral_const_mul, mul_assoc]
      congr 1
      exact integral_prod_mul (μ := volume) (ν := volume)
        (fun t : ℝ ↦ (1 + |t|) ^ w * ‖(𝓕 g₁) t‖)
        (fun t : ℝ ↦ (1 + |t|) ^ w * ‖(𝓕 g₂) t‖)

attribute [local irreducible] DICutoff.order ClassicalDI.M0 Erdos287.M26

theorem actual_jointWeight_budget {N X Z : ℝ}
    (hN : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y L R : ℕ)
    (hM : 0 < M) (hY : 0 < Y) (hL : 0 < L) (hR : 0 < R)
    (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRM : (R : ℝ) ≤ 2 * M) (hRN : (R : ℝ) ≤ N ^ (3 : ℕ))
    (hX : 0 < X) (hZ : 0 < Z) (hXZ : X ≤ Z) (hratioXZ : Z ≤ 4 * X) (hZY : Z ≤ 2 * Y)
    (j i w : ℕ) (hw : w ≤ 28) :
    (∫ s : ℝ, ∫ t : ℝ, jointWeight w
      (typeIHBLogWindowSchwartz DICutoff.order (L := (L : ℝ)) (R := (R : ℝ))
        (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := M) hM)
        (by exact_mod_cast hL) (by exact_mod_cast hR) j i)
      (typeILogWindowSchwartz DICutoff.order
        (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := Y) hY) hX hZ) s t) ≤
      N ^ (2 * ((w + 2 : ℕ) : ℝ) * typeISmoothingExponent + 7 / (10 : ℝ) ^ 18) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hC : (8 : ℝ) ^ w ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hw).trans
      (by norm_num : (8 : ℝ) ^ (28 : ℕ) ≤ 10 ^ 256)).trans
        (fixed_plane_derivative_constant_M26 (Threshold.legacy_quarter_le hN))
  have h₁ := hbWindow_weighted_l1 hN M L R hM hL hR hLR hratio hRM hRN j i w hw
  have h₂ := plainWindow_weighted_l1 hN Y hY hX hZ hXZ hratioXZ hZY w hw
  apply (jointWeight_integral_le w _ _).trans
  calc
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) *
        N ^ (((w + 2 : ℕ) : ℝ) * typeISmoothingExponent + 4 / (10 : ℝ) ^ 18) *
        N ^ (((w + 2 : ℕ) : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) := by
      exact mul_le_mul (mul_le_mul hC h₁ (by positivity) (by positivity)) h₂ (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring

end
end Erdos287.ClassicalDI.FirstPoisson
