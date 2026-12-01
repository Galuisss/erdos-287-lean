import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.Mass
import Erdos287.RootDistributionReduction.PoissonPlaneDerivatives

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order fixedSourceConstant

def typeIISharedMellinMass (g₁ g₂ : 𝓢(ℝ, ℂ)) : ℝ :=
  128 * fixedSourceConstant ^ 2 *
    ∫ p : ℝ × ℝ, typeIFirstJointMellinWeight g₁ g₂ p.1 p.2 ∂(volume.prod volume)

theorem typeIISharedMellinMass_nonneg (g₁ g₂ : 𝓢(ℝ, ℂ)) : 0 ≤ typeIISharedMellinMass g₁ g₂ := by
  unfold typeIISharedMellinMass
  apply mul_nonneg (by positivity)
  exact integral_nonneg fun p => by unfold typeIFirstJointMellinWeight; positivity

theorem typeIISharedMellinMass_le (g₁ g₂ : 𝓢(ℝ, ℂ)) :
    typeIISharedMellinMass g₁ g₂ ≤ 128 * fixedSourceConstant ^ 2 * (8 : ℝ) ^ (12 : ℕ) *
      (∫ t : ℝ, (1 + |t|) ^ (12 : ℕ) * ‖(𝓕 g₁) t‖) *
      (∫ t : ℝ, (1 + |t|) ^ (12 : ℕ) * ‖(𝓕 g₂) t‖) := by
  unfold typeIISharedMellinMass
  rw [integral_prod _ (typeIFirstJointMellinWeight_integrable g₁ g₂)]
  exact (mul_le_mul_of_nonneg_left (typeIFirstJointMellinWeight_integral_le g₁ g₂)
    (by positivity)).trans_eq (by ring)

theorem typeIISharedMellinMass_actual_M26 {N L R : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (Y : ℕ) (hY : 0 < Y)
    (hL : 0 < L) (hR : 0 < R) (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRY : R ≤ 2 * Y) :
    typeIISharedMellinMass
      (typeILogWindowSchwartz DICutoff.order
        (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := Y) hY) hL hR)
      (typeILogWindowSchwartz DICutoff.order
        (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := Y) hY) hL hR) ≤
      N ^ (28 * typeISmoothingExponent + 7 / (10 : ℝ) ^ 18) := by
  let g := typeILogWindowSchwartz DICutoff.order
    (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := Y) hY) hL hR
  have hN0 := pos_of_M26_quarter_le hN
  have hC : fixedSourceConstant ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    simpa only [fixedSourceConstant, DITail.omega] using fixed_plane_derivative_constant_M26 hN
  have hsmall : (128 : ℝ) * 8 ^ (12 : ℕ) ≤ fixedSourceConstant := by norm_num [fixedSourceConstant]
  have hC₃ : 128 * fixedSourceConstant ^ 2 * (8 : ℝ) ^ (12 : ℕ) ≤ N ^ (3 / (10 : ℝ) ^ 18) := by
    calc
      _ = (128 * (8 : ℝ) ^ (12 : ℕ)) * fixedSourceConstant ^ 2 := by ring
      _ ≤ fixedSourceConstant * fixedSourceConstant ^ 2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
      _ = fixedSourceConstant ^ 3 := by ring
      _ ≤ (N ^ (1 / (10 : ℝ) ^ 18)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (zero_le_one.trans fixedSourceConstant_one_le) hC 3
      _ = _ := by rw [← Real.rpow_mul_natCast hN0.le]; congr 1; ring
  have hg := typeILogWindowSchwartz_fourier_weighted12_l1_M26 hN Y hY hL hR hLR hratio hRY
  have hg0 : 0 ≤ ∫ t : ℝ, (1 + |t|) ^ (12 : ℕ) * ‖(𝓕 g) t‖ := integral_nonneg fun _ => by positivity
  calc
    _ ≤ 128 * fixedSourceConstant ^ 2 * (8 : ℝ) ^ (12 : ℕ) *
        (∫ t : ℝ, (1 + |t|) ^ (12 : ℕ) * ‖(𝓕 g) t‖) *
        (∫ t : ℝ, (1 + |t|) ^ (12 : ℕ) * ‖(𝓕 g) t‖) := typeIISharedMellinMass_le g g
    _ ≤ N ^ (3 / (10 : ℝ) ^ 18) * N ^ (14 * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) *
        N ^ (14 * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) :=
      mul_le_mul (mul_le_mul hC₃ hg hg0 (by positivity)) hg hg0 (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring

end
end Erdos287.PairPrimeMoment
