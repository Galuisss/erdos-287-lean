import Mathlib.Tactic
import Mathlib.Data.PNat.Basic

namespace Erdos287.PairPrimeMoment
noncomputable section
open Finset
open scoped Classical

def sharedShortPhysicalRSet (D : ℝ) : Finset ℕ := Icc ⌈D⌉₊ ⌊4 * D⌋₊
def sharedShortPhysicalCSet (C : ℝ) : Finset ℕ+ := (Icc ⌈C⌉₊ ⌊8 * C⌋₊).subtype (0 < ·)

theorem sharedShortPhysicalRSet_mem {D : ℝ} (hD : 0 ≤ D) (r : ℕ) :
    r ∈ sharedShortPhysicalRSet D ↔ D ≤ (r : ℝ) ∧ (r : ℝ) ≤ 4 * D := by
  simp only [sharedShortPhysicalRSet, mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by positivity : 0 ≤ 4 * D)]

theorem sharedShortPhysicalCSet_mem {C : ℝ} (hC : 0 ≤ C) (c : ℕ+) :
    c ∈ sharedShortPhysicalCSet C ↔ C ≤ (c : ℝ) ∧ (c : ℝ) ≤ 8 * C := by
  constructor
  · intro hc
    have hc' : (c : ℕ) ∈ Icc ⌈C⌉₊ ⌊8 * C⌋₊ := mem_subtype.mp hc
    exact ⟨Nat.ceil_le.mp (mem_Icc.mp hc').1,
      (Nat.le_floor_iff (by positivity : 0 ≤ 8 * C)).mp (mem_Icc.mp hc').2⟩
  · intro hc
    exact mem_subtype.mpr (mem_Icc.mpr ⟨Nat.ceil_le.mpr hc.1, Nat.le_floor hc.2⟩)

theorem sharedShortPhysicalCSet_product {D V : ℝ} (hD : 0 < D) (hV : 0 < V)
    (r : ℕ) (m : ℕ+) (hr : r ∈ sharedShortPhysicalRSet D)
    (hm : V ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * V) :
    r * (m : ℕ) ∈ (sharedShortPhysicalCSet (D * V)).image (fun c : ℕ+ ↦ (c : ℕ)) := by
  have hrr := (sharedShortPhysicalRSet_mem hD.le r).mp hr
  have hrpos : 0 < r := by exact_mod_cast hD.trans_le hrr.1
  let c : ℕ+ := ⟨r * (m : ℕ), Nat.mul_pos hrpos m.pos⟩
  refine mem_image.mpr ⟨c, (sharedShortPhysicalCSet_mem (mul_pos hD hV).le c).mpr ?_, rfl⟩
  have hlo := mul_le_mul hrr.1 hm.1 hV.le (Nat.cast_nonneg r)
  have hhi := mul_le_mul hrr.2 hm.2 (by positivity : (0 : ℝ) ≤ (m : ℝ)) (by positivity : 0 ≤ 4 * D)
  constructor
  · exact_mod_cast hlo
  · change ((r * (m : ℕ) : ℕ) : ℝ) ≤ 8 * (D * V)
    push_cast
    nlinarith only [hhi]

theorem sharedShort_divided_annulus {R : ℝ} (hR : 0 < R) (b r : ℕ) (hb : 0 < b) (hbr : b ∣ r)
    (hr : R / 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * R) :
    r / b ∈ sharedShortPhysicalRSet (R / (2 * b)) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hq : ((r / b : ℕ) : ℝ) * b = r := by exact_mod_cast Nat.div_mul_cancel hbr
  apply (sharedShortPhysicalRSet_mem (div_pos hR (by positivity)).le _).mpr
  constructor
  · apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * b)).mpr
    nlinarith only [hq, hr.1]
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * b)).mpr
    nlinarith only [hq, hr.2]

end
end Erdos287.PairPrimeMoment
