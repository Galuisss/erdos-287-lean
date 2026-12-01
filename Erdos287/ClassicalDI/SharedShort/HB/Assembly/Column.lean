import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.ColumnSupport
import Erdos287.ClassicalDI.SharedShort.HB.Columns

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem actualRootFamily_hb_canonical_eq_annulus {n : ℕ} {A : IntegerTemplate sieveDimension}
    {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ℕ → ArithmeticFunction ℂ) (C : Finset ℕ) (HU j b : ℕ)
    (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length))
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N Aux WF s →
      Dispersion.ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    actualRootFamily P hN f C (Icc 1 ⌊2 * (2 : ℝ) ^ b⌋₊) (hbRawShortColumn HU j b box selection)
      mask rPhi r hM w L R =
      actualRootFamily P hN f C (Ico (2 ^ b) (2 ^ (b + 1))) (hbRawShortColumn HU j b box selection)
        mask rPhi r hM w L R := by
  have hfloor : ⌊2 * (2 : ℝ) ^ b⌋₊ = 2 ^ (b + 1) := by
    rw [show 2 * (2 : ℝ) ^ b = ((2 ^ (b + 1) : ℕ) : ℝ) by
      push_cast; rw [pow_succ]; ring, Nat.floor_natCast]
  apply Mobius.Transport.actualRootFamily_restrict_column P hN f C _ _ ?_ _ ?_ mask rPhi r hM w L R
  · intro v hv
    rw [hfloor]
    have hh := mem_Ico.mp hv
    exact mem_Icc.mpr ⟨(Nat.two_pow_pos b).trans_le hh.1, hh.2.le⟩
  · intro v hv hn
    simp only [hbRawShortColumn, dyadicArithmeticFactor, ArithmeticFunction.coe_mk,
      ite_eq_right hn, Complex.ofReal_zero]

end
end Erdos287.ClassicalDI.SharedShort.HB
