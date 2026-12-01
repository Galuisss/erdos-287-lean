import Erdos287.DIZeroFrequency.Block
import Erdos287.DIPoisson.Block

namespace Erdos287.DIZeroFrequency

noncomputable section
open Finset
open scoped SchwartzMap FourierTransform

/-- The zero-frequency majorant uses precisely the Poisson cell. -/
theorem zeroTerm_eq_cellFrequency (r : ℕ) (D C : ℝ) (u v c : ℕ+) (n : ℤ) :
    zeroTerm r D C u v c n = DIPoisson.cellFrequency
      (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r) D C u v c n 0 := by
  unfold DIPoisson.cellFrequency
  simp only [Int.cast_zero, mul_zero]
  simp only [zeroTerm, DIPoisson.cellModulus, DICutoff.schwartzPhi_apply, Complex.real_smul, mul_assoc]
  rfl

/-- Positive `n` indices in the signed-frequency Poisson interface. -/
def positiveIndices (W : ℝ) : Finset ℤ := (Ioc 0 ⌊2 * W⌋₊).image (fun n : ℕ ↦ (n : ℤ))

theorem blockFrequency_zero_eq (r : ℕ) (D C : ℝ) (Us Vs Cs : Finset ℕ+) (Ns : Finset ℕ)
    (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C Us Vs (Ns.image (fun n : ℕ ↦ (n : ℤ))) Cs B 0 =
      zeroBlock r D C Us Vs Cs Ns (fun u v n ↦ B u v n) := by
  simp only [DIPoisson.blockFrequency, DIPoisson.blockCells, sum_product, zeroBlock]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  rw [sum_image (g := fun n : ℕ ↦ (n : ℤ)) (fun _ _ _ _ h ↦ Int.ofNat_injective h)]
  apply sum_congr rfl
  intro n hn
  rw [mul_sum]
  apply sum_congr rfl
  intro c hc
  rw [zeroTerm_eq_cellFrequency]

/-- Corrected zero-frequency estimate directly for the actual Poisson block. -/
theorem blockFrequency_zero_norm_sq_le (r : ℕ) {D C U V W : ℝ}
    (hD : 0 ≤ D) (hC : 0 < C) (hU : 1 ≤ U) (hV : 1 ≤ V) (hW : 1 ≤ W)
    (Us Vs Cs : Finset ℕ+)
    (hUs : ∀ u ∈ Us, U < ((u : ℕ) : ℝ) ∧ ((u : ℕ) : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, V < ((v : ℕ) : ℝ) ∧ ((v : ℕ) : ℝ) ≤ 2 * V)
    (hCs : ∀ c ∈ Cs, C / 2 ≤ ((c : ℕ) : ℝ) ∧ ((c : ℕ) : ℝ) ≤ 5 * C)
    (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C Us Vs (positiveIndices W) Cs B 0‖ ^ 2 ≤
      40000 * D ^ 2 * U * W * (1 + Real.log (2 * V)) ^ 3 *
        (1 + Real.log (2 * W)) ^ 3 *
          coefficientMass Us Vs (Ioc 0 ⌊2 * W⌋₊) (fun u v n ↦ B u v n) := by
  rw [positiveIndices, blockFrequency_zero_eq]
  exact zeroBlock_norm_sq_le r hD hC hU hV hW Us Vs Cs hUs hVs hCs _

end

end Erdos287.DIZeroFrequency
