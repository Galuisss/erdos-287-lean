import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.Rows

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- A nonzero original row has a nonzero original root and original column entry. -/
theorem actualWFRow_nonzero_support {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (f g : ArithmeticFunction ℂ) (C U T V : Finset ℕ) (alpha : ℕ → ℂ) (beta : ℕ → ℕ → ℂ)
    (hrow : actualWFRow A e N hN P f g C U T V alpha beta ≠ 0) :
    ∃ s ∈ C, ∃ u ∈ U, ∃ i : Dispersion.ActualDensityRoot A e N (P.image Prod.snd) T s,
      squarefreeArithmeticFactor g s ≠ 0 ∧ alpha u ≠ 0 ∧
      actualPairCarrierRootWeight P hN (coprimeWFFactor f s) i ≠ 0 ∧
      ∃ v ∈ V, beta u v ≠ 0 := by
  unfold actualWFRow at hrow
  obtain ⟨s, hs, hs0⟩ := exists_ne_zero_of_sum_ne_zero hrow
  obtain ⟨u, hu, hu0⟩ := exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.mp hs0).2
  have hi0 := (mul_ne_zero_iff.mp hu0).2
  unfold actualPairCarrierUnitShortRow at hi0
  obtain ⟨i, hi, hroot⟩ := exists_ne_zero_of_sum_ne_zero hi0
  have hv0 := (mul_ne_zero_iff.mp hroot).2
  unfold unitShortColumn at hv0
  obtain ⟨v, hv, hv0⟩ := exists_ne_zero_of_sum_ne_zero hv0
  exact ⟨s, hs, u, hu, i, (mul_ne_zero_iff.mp hs0).1, (mul_ne_zero_iff.mp hu0).1,
    (mul_ne_zero_iff.mp hroot).1, v, hv, (mul_ne_zero_iff.mp hv0).1⟩

/-- Nonzero canonical HB cells retain the exact product-window support. -/
theorem actualWFRow_hb_nonzero_product {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (f g : ArithmeticFunction ℂ) (C U T V : Finset ℕ) (HU j b : ℕ)
    (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length))
    (r : ℕ) {w : ℝ} (hw : 0 < w) (L R : ℝ)
    (hrow : actualWFRow A e N hN P f g C U T V (fun u => (hbBoxLeft HU j box selection u : ℂ))
      (fun u => smoothProductWindowCoefficient r w L R u (hbRawShortColumn HU j b box selection)) ≠ 0) :
    ∃ s ∈ C, ∃ u ∈ U, ∃ v ∈ V,
      squarefreeArithmeticFactor g s ≠ 0 ∧ hbBoxLeft HU j box selection u ≠ 0 ∧
      hbBoxRight HU j box selection v ≠ 0 ∧
      v ∈ Ico (2 ^ b) (2 ^ (b + 1)) ∧ L < (u : ℝ) * v ∧ (u : ℝ) * v < R := by
  obtain ⟨s, hs, u, hu, i, hsf, halpha, hweight, v, hv, hbeta⟩ :=
    actualWFRow_nonzero_support A e N hN P f g C U T V _ _ hrow
  have hraw : hbRawShortColumn HU j b box selection v ≠ 0 :=
    (mul_ne_zero_iff.mp hbeta).2
  have hvb : v ∈ Ico (2 ^ b) (2 ^ (b + 1)) := by
    by_contra hn
    exact hraw (by simp only [hbRawShortColumn, dyadicArithmeticFactor,
      ArithmeticFunction.coe_mk, ite_eq_right hn, Complex.ofReal_zero])
  have hright : hbBoxRight HU j box selection v ≠ 0 := by
    intro hz
    exact hraw (by simp only [hbRawShortColumn, dyadicArithmeticFactor,
      ArithmeticFunction.coe_mk, ite_eq_left hvb, hz, Complex.ofReal_zero])
  refine ⟨s, hs, u, hu, v, hv, hsf, ?_, hright, hvb, ?_, ?_⟩
  · exact_mod_cast halpha
  · by_contra hn
    exact hbeta (by simp only [smoothProductWindowCoefficient,
      typeILongCutoff_zero_left r hw (le_of_not_gt hn), Complex.ofReal_zero, zero_mul])
  · by_contra hn
    exact hbeta (by simp only [smoothProductWindowCoefficient,
      typeILongCutoff_zero_right r hw (le_of_not_gt hn), Complex.ofReal_zero, zero_mul])

end
end Erdos287.ClassicalDI.SharedShort.HB
