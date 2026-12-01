import Erdos287.DITail.Fixed
import Erdos287.DIZeroFrequency.PoissonBridge

namespace Erdos287.DITail

noncomputable section
open Finset

/-- The positive `n` index set satisfies the signed-interface length bound. -/
theorem positiveIndices_card_le {W : ℝ} (hW : 0 ≤ W) :
    ((DIZeroFrequency.positiveIndices W).card : ℝ) ≤ 2 * W := by
  have hcard : (DIZeroFrequency.positiveIndices W).card = ⌊2 * W⌋₊ := by
    rw [DIZeroFrequency.positiveIndices,
      (card_image_iff (f := fun n : ℕ ↦ (n : ℤ))).mpr (fun _ _ _ _ h ↦ Int.ofNat_injective h)]
    simp
  rw [hcard]
  exact Nat.floor_le (by linarith)

/-- The zero-frequency and Fourier-tail interfaces use the same actual coefficient norm. -/
theorem positive_coefficientMass_eq (Us Vs : Finset ℕ+) (W : ℝ)
    (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    coefficientMass Us Vs (DIZeroFrequency.positiveIndices W) B =
      DIZeroFrequency.coefficientMass Us Vs (Ioc 0 ⌊2 * W⌋₊) (fun u v n ↦ B u v n) := by
  unfold coefficientMass DIZeroFrequency.coefficientMass DIZeroFrequency.positiveIndices
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  exact sum_image (g := fun n : ℕ ↦ (n : ℤ)) (fun _ _ _ _ h ↦ Int.ofNat_injective h)

/-- The complete zero frequency with the same norm used in the actual Fourier tail. -/
theorem positive_zero_frequency_norm_sq_le (r : ℕ) {D C U V W : ℝ}
    (hD : 0 ≤ D) (hC : 0 < C) (hU : 1 ≤ U) (hV : 1 ≤ V) (hW : 1 ≤ W)
    (Us Vs Cs : Finset ℕ+)
    (hUs : ∀ u ∈ Us, U < ((u : ℕ) : ℝ) ∧ ((u : ℕ) : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, V < ((v : ℕ) : ℝ) ∧ ((v : ℕ) : ℝ) ≤ 2 * V)
    (hCs : ∀ c ∈ Cs, C / 2 ≤ ((c : ℕ) : ℝ) ∧ ((c : ℕ) : ℝ) ≤ 5 * C)
    (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C Us Vs (DIZeroFrequency.positiveIndices W) Cs B 0‖ ^ 2 ≤
      40000 * D ^ 2 * U * W * (1 + Real.log (2 * V)) ^ 3 *
        (1 + Real.log (2 * W)) ^ 3 *
          coefficientMass Us Vs (DIZeroFrequency.positiveIndices W) B := by
  rw [positive_coefficientMass_eq]
  exact DIZeroFrequency.blockFrequency_zero_norm_sq_le r hD hC hU hV hW Us Vs Cs hUs hVs hCs B

end

end Erdos287.DITail
