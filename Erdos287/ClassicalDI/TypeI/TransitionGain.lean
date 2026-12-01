import Erdos287.ClassicalDI.TypeI.Transition

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open MeasureTheory Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

def firstGainMass (g₁ g₂ : 𝓢(ℝ, ℂ)) (ε Hnat H : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, ‖(𝓕 g₁) p.1‖ * ‖(𝓕 g₂) p.2‖ *
    (∫ t : ℝ, (1 + |t|) ^ (12 : ℕ) *
      ‖typeIFirstMellinDensity DICutoff.order (2 * Real.pi * (p.1 - p.2)) (ε * (H / Hnat)) t‖)
    ∂(volume.prod volume)

theorem firstGainMass_bound (g₁ g₂ : 𝓢(ℝ, ℂ)) {ε Hnat H : ℝ}
    (hε : |ε| = 1) (hHnat : 0 < Hnat) (hH : 0 < H) :
    firstGainMass g₁ g₂ ε Hnat H ≤
      Real.exp 1000000 * firstNaturalGain Hnat H *
        (∫ p : ℝ × ℝ, FirstPoisson.jointWeight 16 g₁ g₂ p.1 p.2 ∂(volume.prod volume)) := by
  have hi := (FirstPoisson.jointWeight_integrable 16 g₁ g₂).const_mul
    (Real.exp 1000000 * firstNaturalGain Hnat H)
  calc
    _ ≤ ∫ p : ℝ × ℝ, (Real.exp 1000000 * firstNaturalGain Hnat H) *
        FirstPoisson.jointWeight 16 g₁ g₂ p.1 p.2 ∂(volume.prod volume) := by
      apply integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => by positivity) hi
      exact Filter.Eventually.of_forall fun p => by
        have ha : |ε * (H / Hnat)| = H / Hnat := by
          rw [abs_mul, hε, one_mul, abs_of_pos (div_pos hH hHnat)]
        have hh := mul_le_mul_of_nonneg_left
          (firstDensity_weighted12_naturalGain_exp (2 * Real.pi * (p.1 - p.2)) hHnat hH ha)
          (mul_nonneg (norm_nonneg ((𝓕 g₁) p.1)) (norm_nonneg ((𝓕 g₂) p.2)))
        convert hh using 1 <;> dsimp only [FirstPoisson.jointWeight] <;> ring
    _ = _ := integral_const_mul _ _

attribute [local irreducible] DICutoff.order M0

theorem actual_firstGainMass_M0 {N X Z ε Hnat H : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y L R : ℕ)
    (hM : 0 < M) (hY : 0 < Y) (hL : 0 < L) (hR : 0 < R)
    (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRM : (R : ℝ) ≤ 2 * M) (hRN : (R : ℝ) ≤ N ^ (3 : ℕ))
    (hX : 0 < X) (hZ : 0 < Z) (hXZ : X ≤ Z) (hratioXZ : Z ≤ 4 * X) (hZY : Z ≤ 2 * Y)
    (j i : ℕ) (hε : |ε| = 1) (hHnat : 0 < Hnat) (hH : 0 < H) :
    firstGainMass
      (typeIHBLogWindowSchwartz DICutoff.order (L := (L : ℝ)) (R := (R : ℝ))
        (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := M) hM)
        (by exact_mod_cast hL) (by exact_mod_cast hR) j i)
      (typeILogWindowSchwartz DICutoff.order
        (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := Y) hY) hX hZ) ε Hnat H ≤
      N ^ (1 / (10 : ℝ) ^ 12 + 36 * typeISmoothingExponent + 7 / (10 : ℝ) ^ 18) *
        firstNaturalGain Hnat H := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hgain0 := (firstNaturalGain_bounds hHnat.le hH).1
  let g₁ := typeIHBLogWindowSchwartz DICutoff.order (L := (L : ℝ)) (R := (R : ℝ))
    (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := M) hM)
    (by exact_mod_cast hL) (by exact_mod_cast hR) j i
  let g₂ := typeILogWindowSchwartz DICutoff.order
    (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := Y) hY) hX hZ
  have hmass : (∫ p : ℝ × ℝ, FirstPoisson.jointWeight 16 g₁ g₂ p.1 p.2 ∂(volume.prod volume)) ≤
      N ^ (36 * typeISmoothingExponent + 7 / (10 : ℝ) ^ 18) := by
    rw [integral_prod _ (FirstPoisson.jointWeight_integrable 16 g₁ g₂)]
    convert FirstPoisson.actual_jointWeight_budget hN M Y L R
      hM hY hL hR hLR hratio hRM hRN hX hZ hXZ hratioXZ hZY j i 16 (by omega) using 1 <;> norm_num
  have hconst : Real.exp 1000000 ≤ N ^ (1 / (10 : ℝ) ^ 12) :=
    Threshold.exp_oneMillion_le_spectralConstant.trans (Threshold.spectralConstant_le_tiny_power hN)
  apply (firstGainMass_bound g₁ g₂ hε hHnat hH).trans
  calc
    _ ≤ N ^ (1 / (10 : ℝ) ^ 12) * firstNaturalGain Hnat H *
        N ^ (36 * typeISmoothingExponent + 7 / (10 : ℝ) ^ 18) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hconst hgain0) hmass
        (integral_nonneg fun _ => by unfold FirstPoisson.jointWeight; positivity) (by positivity)
    _ = _ := by
      rw [show N ^ (1 / (10 : ℝ) ^ 12 + 36 * typeISmoothingExponent + 7 / (10 : ℝ) ^ 18) =
        N ^ (1 / (10 : ℝ) ^ 12) * N ^ (36 * typeISmoothingExponent + 7 / (10 : ℝ) ^ 18) by
          rw [← Real.rpow_add hN0]; congr 1; ring]
      ring

end
end Erdos287.ClassicalDI.TypeI
