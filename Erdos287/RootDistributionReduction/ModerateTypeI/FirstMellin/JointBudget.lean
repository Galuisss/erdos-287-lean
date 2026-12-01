import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.JointFourier
import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.PairMass

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory
open scoped SchwartzMap FourierTransform

 def typeIFirstJointMellinWeight (g₁ g₂ : 𝓢(ℝ, ℂ)) (s t : ℝ) : ℝ :=
  ‖(𝓕 g₁) s‖ * ‖(𝓕 g₂) t‖ * (1 + |2 * Real.pi * (s - t)|) ^ (12 : ℕ)

 theorem typeIFirstJointMellinWeight_le (g₁ g₂ : 𝓢(ℝ, ℂ)) (s t : ℝ) :
    typeIFirstJointMellinWeight g₁ g₂ s t ≤ (8 : ℝ) ^ (12 : ℕ) *
      (((1 + |s|) ^ (12 : ℕ) * ‖(𝓕 g₁) s‖) * ((1 + |t|) ^ (12 : ℕ) * ‖(𝓕 g₂) t‖)) := by
  have h := mul_le_mul_of_nonneg_left (logPhasePair_weight12 s t)
    (mul_nonneg (norm_nonneg ((𝓕 g₁) s)) (norm_nonneg ((𝓕 g₂) t)))
  dsimp only [typeIFirstJointMellinWeight]
  nlinarith only [h]

 theorem typeIFirstJointMellinWeight_integrable (g₁ g₂ : 𝓢(ℝ, ℂ)) :
    Integrable (fun p : ℝ × ℝ ↦ typeIFirstJointMellinWeight g₁ g₂ p.1 p.2) (volume.prod volume) := by
  have hw₁ := schwartz_weighted12_integrable (𝓕 g₁)
  have hw₂ := schwartz_weighted12_integrable (𝓕 g₂)
  apply ((hw₁.mul_prod hw₂).const_mul ((8 : ℝ) ^ (12 : ℕ))).mono'
    (by unfold typeIFirstJointMellinWeight; fun_prop)
  exact Filter.Eventually.of_forall fun p ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold typeIFirstJointMellinWeight; positivity)]
    exact typeIFirstJointMellinWeight_le g₁ g₂ p.1 p.2

 theorem typeIFirstJointMellinWeight_integral_le (g₁ g₂ : 𝓢(ℝ, ℂ)) :
    (∫ s : ℝ, ∫ t : ℝ, typeIFirstJointMellinWeight g₁ g₂ s t) ≤ (8 : ℝ) ^ (12 : ℕ) *
      (∫ t : ℝ, (1 + |t|) ^ (12 : ℕ) * ‖(𝓕 g₁) t‖) *
      (∫ t : ℝ, (1 + |t|) ^ (12 : ℕ) * ‖(𝓕 g₂) t‖) := by
  have hw₁ := schwartz_weighted12_integrable (𝓕 g₁)
  have hw₂ := schwartz_weighted12_integrable (𝓕 g₂)
  rw [← integral_prod _ (typeIFirstJointMellinWeight_integrable g₁ g₂)]
  calc
    _ ≤ ∫ p : ℝ × ℝ, (8 : ℝ) ^ (12 : ℕ) *
        (((1 + |p.1|) ^ (12 : ℕ) * ‖(𝓕 g₁) p.1‖) * ((1 + |p.2|) ^ (12 : ℕ) * ‖(𝓕 g₂) p.2‖))
          ∂(volume.prod volume) := by
      apply integral_mono (typeIFirstJointMellinWeight_integrable g₁ g₂) ((hw₁.mul_prod hw₂).const_mul _)
      intro p
      exact typeIFirstJointMellinWeight_le g₁ g₂ p.1 p.2
    _ = _ := by
      rw [integral_const_mul, mul_assoc]
      congr 1
      exact integral_prod_mul (μ := volume) (ν := volume)
        (fun t : ℝ ↦ (1 + |t|) ^ (12 : ℕ) * ‖(𝓕 g₁) t‖)
        (fun t : ℝ ↦ (1 + |t|) ^ (12 : ℕ) * ‖(𝓕 g₂) t‖)

attribute [local irreducible] sieveDimension M26 DICutoff.order

 theorem typeIHBLogWindowSchwartz_weighted12_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M L R : ℕ) (hM : 0 < M) (hL : 0 < L) (hR : 0 < R)
    (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRM : (R : ℝ) ≤ 2 * M) (hRN : (R : ℝ) ≤ N ^ (3 : ℕ))
    (j i : ℕ) :
    (∫ t : ℝ, (1 + |t|) ^ (12 : ℕ) *
      ‖(𝓕 (typeIHBLogWindowSchwartz DICutoff.order (L := (L : ℝ)) (R := (R : ℝ))
        (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) hM)
        (by exact_mod_cast hL) (by exact_mod_cast hR) j i)) t‖) ≤
      N ^ (14 * typeISmoothingExponent + 4 / (10 : ℝ) ^ 18) := by
  unfold typeIHBLogWindowSchwartz
  split_ifs
  · exact typeILogWeightedWindowSchwartz_fourier_weighted12_l1_M26 hN M L R hM hL hR hLR hratio hRM hRN
  · apply (typeILogWindowSchwartz_fourier_weighted12_l1_M26 hN M hM
      (by exact_mod_cast hL) (by exact_mod_cast hR) (by exact_mod_cast hLR)
      (by exact_mod_cast hratio) hRM).trans
    exact Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num)

 theorem typeIFirstJointMellinWeight_actual_M26 {N X Z : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y L R : ℕ)
    (hM : 0 < M) (hY : 0 < Y) (hL : 0 < L) (hR : 0 < R)
    (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRM : (R : ℝ) ≤ 2 * M) (hRN : (R : ℝ) ≤ N ^ (3 : ℕ))
    (hX : 0 < X) (hZ : 0 < Z) (hXZ : X ≤ Z) (hratioXZ : Z ≤ 4 * X) (hZY : Z ≤ 2 * Y)
    (j i : ℕ) :
    (∫ s : ℝ, ∫ t : ℝ, typeIFirstJointMellinWeight
      (typeIHBLogWindowSchwartz DICutoff.order (L := (L : ℝ)) (R := (R : ℝ))
        (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) hM)
        (by exact_mod_cast hL) (by exact_mod_cast hR) j i)
      (typeILogWindowSchwartz DICutoff.order
        (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := Y) hY) hX hZ) s t) ≤
      N ^ (28 * typeISmoothingExponent + 7 * DITail.omega) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hC : (8 : ℝ) ^ (12 : ℕ) ≤ N ^ DITail.omega :=
    (by norm_num : (8 : ℝ) ^ (12 : ℕ) ≤ 10 ^ 256).trans (fixed_plane_derivative_constant_M26 hN)
  have h₁ := typeIHBLogWindowSchwartz_weighted12_M26 hN M L R hM hL hR hLR hratio hRM hRN j i
  have h₂ := typeILogWindowSchwartz_fourier_weighted12_l1_M26 hN Y hY hX hZ hXZ hratioXZ hZY
  apply (typeIFirstJointMellinWeight_integral_le _ _).trans
  calc
    _ ≤ N ^ DITail.omega * N ^ (14 * typeISmoothingExponent + 4 / (10 : ℝ) ^ 18) *
        N ^ (14 * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) := by
      apply mul_le_mul (mul_le_mul hC h₁ (by positivity) (by positivity)) h₂ (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      norm_num [DITail.omega]
      ring

end

end Erdos287.PairPrimeMoment
