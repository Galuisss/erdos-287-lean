import Erdos287.ClassicalDI.FirstPoisson.All

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open MeasureTheory Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

theorem firstDensity_weighted12_transition_abs_exp (twist : ℝ) {a Hnat H : ℝ}
    (hHnat : 0 < Hnat) (hH : 0 < H) (ha : |a| = H / Hnat) :
    (∫ t : ℝ, (1 + |t|) ^ (12 : ℕ) *
      ‖typeIFirstMellinDensity DICutoff.order twist a t‖) ≤
      Real.exp 1000000 * (1 + |twist|) ^ (16 : ℕ) * (Hnat / H) ^ (2 : ℕ) := by
  have hraw := FirstPoisson.firstDensity_weighted_l1_decay DICutoff.order 12 2
    (by norm_num [DICutoff.order]) twist a
  have he : (2 : ℝ) ^ (12 + 1 : ℕ) * FirstPoisson.profileBudget DICutoff.order (12 + 2) 2 twist *
      Real.pi = FirstPoisson.mellinConstant 12 2 * (1 + |twist|) ^ (16 : ℕ) := by
    rw [FirstPoisson.profileBudget_twist]
    unfold FirstPoisson.mellinConstant
    norm_num only [Nat.reduceAdd]
    ring
  rw [he, ha] at hraw
  have hden : (H / Hnat) ^ (2 : ℕ) ≤ (1 + H / Hnat) ^ (2 : ℕ) := by
    have hp := div_pos hH hHnat
    nlinarith
  calc
    _ ≤ FirstPoisson.mellinConstant 12 2 * (1 + |twist|) ^ (16 : ℕ) /
        (1 + H / Hnat) ^ (2 : ℕ) := hraw
    _ ≤ FirstPoisson.mellinConstant 12 2 * (1 + |twist|) ^ (16 : ℕ) /
        (H / Hnat) ^ (2 : ℕ) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (FirstPoisson.mellinConstant_nonneg 12 2) (by positivity))
        (sq_pos_of_pos (div_pos hH hHnat)) hden
    _ = FirstPoisson.mellinConstant 12 2 * (1 + |twist|) ^ (16 : ℕ) * (Hnat / H) ^ (2 : ℕ) := by
      field_simp
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right FirstPoisson.mellinConstant12_two_le_exp (by positivity)) (by positivity)

theorem firstDensity_weighted12_signed_transition_exp (twist ε : ℝ) {Hnat H : ℝ}
    (hε : |ε| = 1) (hHnat : 0 < Hnat) (hH : 0 < H) :
    (∫ t : ℝ, (1 + |t|) ^ (12 : ℕ) *
      ‖typeIFirstMellinDensity DICutoff.order twist (ε * (H / Hnat)) t‖) ≤
      Real.exp 1000000 * (1 + |twist|) ^ (16 : ℕ) * (Hnat / H) ^ (2 : ℕ) := by
  apply firstDensity_weighted12_transition_abs_exp twist hHnat hH
  rw [abs_mul, hε, one_mul, abs_of_pos (div_pos hH hHnat)]

def firstNaturalGain (Hnat H : ℝ) : ℝ := min 1 ((Hnat / H) ^ (2 : ℕ))

theorem firstDensity_weighted12_naturalGain_exp (twist : ℝ) {a Hnat H : ℝ}
    (hHnat : 0 < Hnat) (hH : 0 < H) (ha : |a| = H / Hnat) :
    (∫ t : ℝ, (1 + |t|) ^ (12 : ℕ) *
      ‖typeIFirstMellinDensity DICutoff.order twist a t‖) ≤
      Real.exp 1000000 * (1 + |twist|) ^ (16 : ℕ) * firstNaturalGain Hnat H := by
  have hK0 : 0 ≤ Real.exp 1000000 * (1 + |twist|) ^ (16 : ℕ) := by positivity
  have hraw := FirstPoisson.firstDensity_weighted_l1_decay DICutoff.order 12 2
    (by norm_num [DICutoff.order]) twist a
  have he : (2 : ℝ) ^ (12 + 1 : ℕ) * FirstPoisson.profileBudget DICutoff.order (12 + 2) 2 twist *
      Real.pi = FirstPoisson.mellinConstant 12 2 * (1 + |twist|) ^ (16 : ℕ) := by
    rw [FirstPoisson.profileBudget_twist]
    unfold FirstPoisson.mellinConstant
    norm_num only [Nat.reduceAdd]
    ring
  rw [he] at hraw
  have huniform : (∫ t : ℝ, (1 + |t|) ^ (12 : ℕ) *
      ‖typeIFirstMellinDensity DICutoff.order twist a t‖) ≤
      Real.exp 1000000 * (1 + |twist|) ^ (16 : ℕ) := by
    apply hraw.trans
    calc
      _ ≤ FirstPoisson.mellinConstant 12 2 * (1 + |twist|) ^ (16 : ℕ) :=
        div_le_self (mul_nonneg (FirstPoisson.mellinConstant_nonneg 12 2) (by positivity))
          (by nlinarith only [abs_nonneg a, sq_nonneg (|a|)])
      _ ≤ _ := mul_le_mul_of_nonneg_right FirstPoisson.mellinConstant12_two_le_exp (by positivity)
  unfold firstNaturalGain
  rw [mul_min_of_nonneg _ _ hK0, mul_one]
  exact le_min huniform (firstDensity_weighted12_transition_abs_exp twist hHnat hH ha)

theorem firstNaturalGain_bounds {Hnat H : ℝ} (hHnat : 0 ≤ Hnat) (hH : 0 < H) :
    0 ≤ firstNaturalGain Hnat H ∧ firstNaturalGain Hnat H ≤ 1 ∧
      firstNaturalGain Hnat H * H ≤ Hnat := by
  have hnonneg : 0 ≤ firstNaturalGain Hnat H := by unfold firstNaturalGain; positivity
  have hgain : firstNaturalGain Hnat H ≤ 1 := min_le_left _ _
  refine ⟨hnonneg, hgain, ?_⟩
  by_cases hHH : Hnat ≤ H
  · have hr : 0 ≤ Hnat / H := div_nonneg hHnat hH.le
    have hr1 : Hnat / H ≤ 1 := (div_le_one hH).mpr hHH
    have hs : (Hnat / H) ^ (2 : ℕ) ≤ Hnat / H := by nlinarith
    exact ((mul_le_mul_of_nonneg_right (min_le_right 1 ((Hnat / H) ^ (2 : ℕ))) hH.le).trans
      (mul_le_mul_of_nonneg_right hs hH.le)).trans_eq (div_mul_cancel₀ _ hH.ne')
  · exact ((mul_le_mul_of_nonneg_right hgain hH.le).trans_eq (one_mul H)).trans (le_of_lt (lt_of_not_ge hHH))

theorem firstNaturalGain_diagonal {Hnat H : ℝ} (hHnat : 0 ≤ Hnat) (hH : 0 < H) :
    firstNaturalGain Hnat H ^ (2 : ℕ) * H ≤ Hnat := by
  obtain ⟨ha0, ha1, haH⟩ := firstNaturalGain_bounds hHnat hH
  have ha2 : firstNaturalGain Hnat H ^ (2 : ℕ) ≤ firstNaturalGain Hnat H := by nlinarith
  exact (mul_le_mul_of_nonneg_right ha2 hH.le).trans haH

theorem firstNaturalGain_fourth_height {Hnat H : ℝ} (hHnat : 0 ≤ Hnat) (hH : 0 < H) :
    firstNaturalGain Hnat H ^ (4 : ℕ) * H ^ (2 : ℕ) ≤
      Hnat ^ (2 : ℕ) * firstNaturalGain Hnat H := by
  obtain ⟨ha0, ha1, haH⟩ := firstNaturalGain_bounds hHnat hH
  have ha2 : firstNaturalGain Hnat H ^ (2 : ℕ) ≤ firstNaturalGain Hnat H := by nlinarith
  have hsq := pow_le_pow_left₀ (mul_nonneg ha0 hH.le) haH 2
  have hh := mul_le_mul hsq ha2 (sq_nonneg _) (sq_nonneg Hnat)
  nlinarith only [hh]

def firstTransitionMass (g₁ g₂ : 𝓢(ℝ, ℂ)) (Hnat H : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, ‖(𝓕 g₁) p.1‖ * ‖(𝓕 g₂) p.2‖ *
    (∫ t : ℝ, (1 + |t|) ^ (12 : ℕ) *
      ‖typeIFirstMellinDensity DICutoff.order (2 * Real.pi * (p.1 - p.2)) (H / Hnat) t‖)
    ∂(volume.prod volume)

theorem firstTransitionMass_bound (g₁ g₂ : 𝓢(ℝ, ℂ)) {Hnat H : ℝ}
    (hHnat : 0 < Hnat) (hH : 0 < H) :
    firstTransitionMass g₁ g₂ Hnat H ≤
      Real.exp 1000000 * (Hnat / H) ^ (2 : ℕ) *
        (∫ p : ℝ × ℝ, FirstPoisson.jointWeight 16 g₁ g₂ p.1 p.2 ∂(volume.prod volume)) := by
  have hi := (FirstPoisson.jointWeight_integrable 16 g₁ g₂).const_mul
    (Real.exp 1000000 * (Hnat / H) ^ (2 : ℕ))
  calc
    _ ≤ ∫ p : ℝ × ℝ, (Real.exp 1000000 * (Hnat / H) ^ (2 : ℕ)) *
        FirstPoisson.jointWeight 16 g₁ g₂ p.1 p.2 ∂(volume.prod volume) := by
      apply integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => by positivity) hi
      exact Filter.Eventually.of_forall fun p => by
        have hh := mul_le_mul_of_nonneg_left
          (FirstPoisson.firstDensity_weighted12_transition_exp
            (2 * Real.pi * (p.1 - p.2)) hHnat hH)
          (mul_nonneg (norm_nonneg ((𝓕 g₁) p.1)) (norm_nonneg ((𝓕 g₂) p.2)))
        convert hh using 1 <;> dsimp only [FirstPoisson.jointWeight] <;> ring
    _ = _ := integral_const_mul _ _

attribute [local irreducible] DICutoff.order M0

theorem actual_firstTransitionMass_M0 {N X Z Hnat H : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y L R : ℕ)
    (hM : 0 < M) (hY : 0 < Y) (hL : 0 < L) (hR : 0 < R)
    (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRM : (R : ℝ) ≤ 2 * M) (hRN : (R : ℝ) ≤ N ^ (3 : ℕ))
    (hX : 0 < X) (hZ : 0 < Z) (hXZ : X ≤ Z) (hratioXZ : Z ≤ 4 * X) (hZY : Z ≤ 2 * Y)
    (j i : ℕ) (hHnat : 0 < Hnat) (hH : 0 < H) :
    firstTransitionMass
      (typeIHBLogWindowSchwartz DICutoff.order (L := (L : ℝ)) (R := (R : ℝ))
        (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := M) hM)
        (by exact_mod_cast hL) (by exact_mod_cast hR) j i)
      (typeILogWindowSchwartz DICutoff.order
        (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := Y) hY) hX hZ) Hnat H ≤
      N ^ (1 / (10 : ℝ) ^ 12 + 36 * typeISmoothingExponent + 7 / (10 : ℝ) ^ 18) *
        (Hnat / H) ^ (2 : ℕ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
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
  apply (firstTransitionMass_bound g₁ g₂ hHnat hH).trans
  calc
    _ ≤ N ^ (1 / (10 : ℝ) ^ 12) * (Hnat / H) ^ (2 : ℕ) *
        N ^ (36 * typeISmoothingExponent + 7 / (10 : ℝ) ^ 18) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hconst (by positivity)) hmass
        (integral_nonneg fun _ => by unfold FirstPoisson.jointWeight; positivity) (by positivity)
    _ = _ := by
      rw [show N ^ (1 / (10 : ℝ) ^ 12 + 36 * typeISmoothingExponent + 7 / (10 : ℝ) ^ 18) =
        N ^ (1 / (10 : ℝ) ^ 12) * N ^ (36 * typeISmoothingExponent + 7 / (10 : ℝ) ^ 18) by
          rw [← Real.rpow_add hN0]; congr 1; ring]
      ring

theorem transition_cutoff_inflation {Hnat H : ℝ} (hH : 0 < H) :
    H ^ (2 : ℕ) * (Hnat / H) ^ (2 : ℕ) = Hnat ^ (2 : ℕ) := by
  field_simp

theorem maxOneHeight_inflation {Hnat : ℝ} :
    (max 1 Hnat) ^ (2 : ℕ) * (Hnat / max 1 Hnat) ^ (2 : ℕ) = Hnat ^ (2 : ℕ) :=
  transition_cutoff_inflation (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

theorem firstTransitionExponent_payment :
    1 / (10 : ℝ) ^ 12 + 36 * typeISmoothingExponent + 7 / (10 : ℝ) ^ 18 ≤ τ / 1000 := by
  norm_num [typeISmoothingExponent, τ]

end
end Erdos287.ClassicalDI.TypeI
