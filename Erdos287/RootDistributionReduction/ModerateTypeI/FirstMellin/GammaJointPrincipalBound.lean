import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GammaPrincipalBound
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.JointMellin

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order preSieveModulus preSieveCutoff

theorem unitWFCoprimePrefixPrincipalFrequency_joint_payment_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (hV : ∀ v ∈ V, 0 < v) (β : ℕ → ℂ) (H : ℕ → ℕ → ℕ → ℝ)
    (M Y : ℕ) (hM : 2 ≤ M) (hY : 0 < Y) (hMR : ((2 * M - 1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (j i : ℕ) {X Z : ℝ} (hX : 0 < X) (hZ : 0 < Z)
    (hXZ : X ≤ Z) (hratio : Z ≤ 4 * X) (hZY : Z ≤ 2 * Y)
    (hF : ∀ s t : ℝ,
      ‖unitWFCoprimePrefixFrequency e N hN g P T S K D V
        (fun v ↦ β v * star (physicalLogPhase (2 * Real.pi * t) v))
        (fun c aux r v ↦ actualUnitSplitLabelFourierModel A e N hN f DICutoff.order ((M : ℝ) / 2)
          (2 * Real.pi * (s - t)) (H c aux r) c aux r v)‖ ≤
      (1 + |2 * Real.pi * (s - t)|) ^ (12 : ℕ) *
        (N ^ (typeISmoothingExponent + 3 / (10 : ℝ) ^ 18) * N ^ (1 - DispersionExponents.tau / 3))) :
    let ψ := fun (v : ℕ) ↦ typeIJointSchwartz DICutoff.order
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) (by omega)) (typeILongWidth N Y)
      j i (M - 1) (2 * M - 1) (by omega) X Z v
    ‖unitWFCoprimePrefixPrincipalFrequency A e N hN f g P T S K D V β ψ H‖ ≤
      N ^ (1 - DispersionExponents.tau / 4) := by
  intro ψ
  have hM0 : 0 < M := by omega
  have hL : 0 < M - 1 := by omega
  have hR : 0 < 2 * M - 1 := by omega
  have hMℝ : (0 : ℝ) < M := by exact_mod_cast hM0
  let g₁ := typeIHBLogWindowSchwartz DICutoff.order
    (L := ((M - 1 : ℕ) : ℝ)) (R := ((2 * M - 1 : ℕ) : ℝ))
    (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) hM0)
    (by exact_mod_cast hL) (by exact_mod_cast hR) j i
  let g₂ := typeILogWindowSchwartz DICutoff.order
    (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := Y) hY) hX hZ
  have hmass : (∫ s : ℝ, ∫ t : ℝ, typeIFirstJointMellinWeight g₁ g₂ s t) ≤
      N ^ (28 * typeISmoothingExponent + 7 * DITail.omega) := by
    exact typeIFirstJointMellinWeight_actual_M26 hN M Y (M - 1) (2 * M - 1) hM0 hY hL hR
      (by omega) (by omega) (by exact_mod_cast Nat.sub_le (2 * M) 1) hMR hX hZ hXZ hratio hZY j i
  apply unitWFCoprimePrefixPrincipalFrequency_profile_payment_M26 A e hN f g P T S K D V hV β ψ H
    DICutoff.order g₁ g₂ (by positivity : (0 : ℝ) < (M : ℝ) / 2) ?_ hmass hF
  intro v hv u
  apply typeIJointSchwartz_eq_log_profiles DICutoff.order
    (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) hM0)
    (typeILongWidth_pos (pos_of_M26_quarter_le hN) hY) hX hZ j i (M - 1) (2 * M - 1)
    (by omega) (by omega) (by positivity)
  · rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    have hm2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith only [hm2]
  · rw [Nat.cast_sub (by omega : 1 ≤ 2 * M), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith only [hMℝ]
  · exact_mod_cast hV v hv

end

end Erdos287.PairPrimeMoment
