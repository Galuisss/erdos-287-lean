import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.PrefixMellin

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order

 theorem unitWFCoprimePrefixPrincipalFrequency_joint_mellin {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (hV : ∀ v ∈ V, 0 < v) (β : ℕ → ℂ) (H : ℕ → ℕ → ℕ → ℝ)
    (M Y : ℕ) (hM : 2 ≤ M) (hY : 0 < Y) (j i : ℕ) {X Z : ℝ} (hX : 0 < X) (hZ : 0 < Z) :
    let g₁ := typeIHBLogWindowSchwartz DICutoff.order
      (L := ((M - 1 : ℕ) : ℝ)) (R := ((2 * M - 1 : ℕ) : ℝ))
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) (by omega))
      (by exact_mod_cast (show 0 < M - 1 by omega)) (by exact_mod_cast (show 0 < 2 * M - 1 by omega)) j i
    let g₂ := typeILogWindowSchwartz DICutoff.order
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := Y) hY) hX hZ
    let ψ := fun (v : ℕ) ↦ typeIJointSchwartz DICutoff.order
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) (by omega)) (typeILongWidth N Y)
      j i (M - 1) (2 * M - 1) (by omega) X Z v
    unitWFCoprimePrefixPrincipalFrequency A e N hN f g P T S K D V β ψ H =
      ∫ p : ℝ × ℝ, productWindowMellinKernel g₁ g₂ ((M : ℝ) / 2) 1 1 p.1 p.2 *
        unitWFCoprimePrefixFrequency e N hN g P T S K D V
          (fun v ↦ β v * star (physicalLogPhase (2 * Real.pi * p.2) v))
          (fun s aux r v ↦ actualUnitSplitLabelFourierModel A e N hN f DICutoff.order ((M : ℝ) / 2)
            (2 * Real.pi * (p.1 - p.2)) (H s aux r) s aux r v) ∂(volume.prod volume) := by
  intro g₁ g₂ ψ
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  apply unitWFCoprimePrefixPrincipalFrequency_profile_mellin A e N hN f g P T S K D V hV β ψ H
    DICutoff.order g₁ g₂ (by positivity : (0 : ℝ) < (M : ℝ) / 2)
  intro v hv u
  apply typeIJointSchwartz_eq_log_profiles DICutoff.order
    (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) (by omega))
    (typeILongWidth_pos (pos_of_M26_quarter_le hN) hY) hX hZ j i (M - 1) (2 * M - 1)
    (by omega) (by omega) (by positivity)
  · rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    have hm2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith only [hm2]
  · rw [Nat.cast_sub (by omega : 1 ≤ 2 * M), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith only [hM0]
  · exact_mod_cast hV v hv

end

end Erdos287.PairPrimeMoment
