import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.Finite
import Erdos287.ClassicalDI.SharedShort.HB.Columns

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
  (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
  (P : Finset (ℕ × ℕ)) (f g : ArithmeticFunction ℂ) (C U T : Finset ℕ)
  (alpha : ℕ → ℂ)

/-- The finite short dyad carries exactly the original dyadic HB column. -/
theorem actualWFRow_hb_dyadic_column (HU j b Y : ℕ)
    (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length))
    (r : ℕ) (w L R : ℝ) :
    actualWFRow A e N hN P f g C U T (dyadicSlice (Icc 1 Y) b) alpha
      (fun u => smoothProductWindowCoefficient r w L R u
        (fun v => (hbBoxRight HU j box selection v : ℂ))) =
    actualWFRow A e N hN P f g C U T (dyadicSlice (Icc 1 Y) b) alpha
      (fun u => smoothProductWindowCoefficient r w L R u (hbRawShortColumn HU j b box selection)) := by
  apply actualWFRow_column_congr
  intro u hu v hv
  have hvb := dyadicSlice_subset_interval (fun v hv => (mem_Icc.mp hv).1) b hv
  simp only [smoothProductWindowCoefficient, hbRawShortColumn, dyadicArithmeticFactor,
    ArithmeticFunction.coe_mk, ite_eq_left hvb]

/-- The original product cutoff supplies the zero extension through the top of a short dyad. -/
theorem actualWFRow_hb_column_extend (HU j b Y : ℕ)
    (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length))
    (hU : ∀ u ∈ U, 1 ≤ u) (r : ℕ) {w : ℝ} (hw : 0 < w) (L R : ℝ)
    (hR : R ≤ Y) :
    actualWFRow A e N hN P f g C U T (dyadicSlice (Icc 1 Y) b) alpha
      (fun u => smoothProductWindowCoefficient r w L R u (hbRawShortColumn HU j b box selection)) =
    actualWFRow A e N hN P f g C U T (Icc 1 (2 ^ (b + 1))) alpha
      (fun u => smoothProductWindowCoefficient r w L R u (hbRawShortColumn HU j b box selection)) := by
  apply actualWFRow_column_carrier_congr
  intro u hu v hv
  have hraw : hbRawShortColumn HU j b box selection v ≠ 0 := by
    intro hz
    exact hv (by simp only [smoothProductWindowCoefficient, hz, mul_zero])
  have hvb : v ∈ Ico (2 ^ b) (2 ^ (b + 1)) := by
    by_contra hn
    exact hraw (by simp only [hbRawShortColumn, dyadicArithmeticFactor,
      ArithmeticFunction.coe_mk, ite_eq_right hn, Complex.ofReal_zero])
  have hv0 : 0 < v := (Nat.two_pow_pos b).trans_le (mem_Ico.mp hvb).1
  have hprod : (u : ℝ) * v < R := by
    by_contra hn
    exact hv (by simp only [smoothProductWindowCoefficient,
      typeILongCutoff_zero_right r hw (le_of_not_gt hn), Complex.ofReal_zero, zero_mul])
  have hvY : v ≤ Y := by
    have hle : (v : ℝ) ≤ (u : ℝ) * v := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ u by exact_mod_cast hU u hu) (Nat.cast_nonneg v)
    exact_mod_cast (hle.trans (hprod.le.trans hR))
  have hindex : Erdos287.FactorableUpper.dyadicIndex v = b :=
    Nat.log_eq_of_pow_le_of_lt_pow (mem_Ico.mp hvb).1 (mem_Ico.mp hvb).2
  exact iff_of_true (mem_filter.mpr ⟨mem_Icc.mpr ⟨hv0, hvY⟩, hindex⟩)
    (mem_Icc.mpr ⟨hv0, (mem_Ico.mp hvb).2.le⟩)

theorem actualWFRow_hb_column_canonical (HU j b Y : ℕ)
    (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length))
    (hU : ∀ u ∈ U, 1 ≤ u) (r : ℕ) {w : ℝ} (hw : 0 < w) (L R : ℝ)
    (hR : R ≤ Y) :
    actualWFRow A e N hN P f g C U T (dyadicSlice (Icc 1 Y) b) alpha
      (fun u => smoothProductWindowCoefficient r w L R u
        (fun v => (hbBoxRight HU j box selection v : ℂ))) =
    actualWFRow A e N hN P f g C U T (Icc 1 ⌊2 * (2 : ℝ) ^ b⌋₊) alpha
      (fun u => smoothProductWindowCoefficient r w L R u (hbRawShortColumn HU j b box selection)) := by
  have hfloor : ⌊2 * (2 : ℝ) ^ b⌋₊ = 2 ^ (b + 1) := by
    rw [show 2 * (2 : ℝ) ^ b = ((2 ^ (b + 1) : ℕ) : ℝ) by
      push_cast; rw [pow_succ]; ring, Nat.floor_natCast]
  rw [hfloor, actualWFRow_hb_dyadic_column A e N hN P f g C U T alpha HU j b Y box selection r w L R]
  exact actualWFRow_hb_column_extend A e N hN P f g C U T alpha HU j b Y box selection hU r hw L R hR

end
end Erdos287.ClassicalDI.SharedShort.HB
