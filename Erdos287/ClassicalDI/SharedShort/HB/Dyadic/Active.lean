import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.Geometry

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem actualPairCarrierRootWeight_mem {n : ℕ} {A : IntegerTemplate sieveDimension}
    {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {s : ℕ}
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i : Dispersion.ActualDensityRoot A e N Aux WF s)
    (hi : actualPairCarrierRootWeight P hN f i ≠ 0) :
    (i.1.val.2 * s, i.1.val.1) ∈ P := by
  by_contra hn
  exact hi (by simp only [actualPairCarrierRootWeight, ite_eq_right hn])

/-- A nonzero canonical cell retains an actual original HB product in the original prime window. -/
theorem actualWFRow_hb_window_nonzero {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (f g : ArithmeticFunction ℂ) (C T : Finset ℕ) (X Y HU j a b block : ℕ)
    (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length))
    (r : ℕ) {w : ℝ} (hw : 0 < w)
    (hrow : actualWFRow A e N hN P f g C (dyadicSlice (Icc 1 Y) a) T
      (Icc 1 ⌊2 * (2 : ℝ) ^ b⌋₊) (fun u => (hbBoxLeft HU j box selection u : ℂ))
      (fun u => smoothProductWindowCoefficient r w (hbWindowLower X block) (hbWindowUpper Y block) u
        (hbRawShortColumn HU j b box selection)) ≠ 0) :
    ∃ s ∈ C, ∃ u ∈ dyadicSlice (Icc 1 Y) a, ∃ v ∈ Ico (2 ^ b) (2 ^ (b + 1)),
      squarefreeArithmeticFactor g s ≠ 0 ∧ hbBoxLeft HU j box selection u ≠ 0 ∧
      hbBoxRight HU j box selection v ≠ 0 ∧
      u * v ∈ dyadicSlice (Ioc X Y) block := by
  obtain ⟨s, hs, u, hu, v, hv, hsf, halpha, hbeta, hvb, hlo, hhi⟩ :=
    actualWFRow_hb_nonzero_product A e N hN P f g C _ T _ HU j b box selection r hw _ _ hrow
  refine ⟨s, hs, u, hu, v, hvb, hsf, halpha, hbeta, ?_⟩
  apply (mem_hbWindow_iff X Y block (u * v)).mpr
  exact_mod_cast (show (hbWindowLower X block : ℝ) < (u : ℝ) * v ∧
    (u : ℝ) * v ≤ hbWindowUpper Y block from ⟨hlo, hhi.le⟩)

/-- The physical HB dyadic lengths retain the original external x prefactor. -/
theorem actualWFRow_hb_window_scale {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (f g : ArithmeticFunction ℂ) (C T : Finset ℕ) (X Y HU j a b block : ℕ)
    (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length))
    (r : ℕ) {w : ℝ} (hw : 0 < w)
    (hrow : actualWFRow A e N hN P f g C (dyadicSlice (Icc 1 Y) a) T
      (Icc 1 ⌊2 * (2 : ℝ) ^ b⌋₊) (fun u => (hbBoxLeft HU j box selection u : ℂ))
      (fun u => smoothProductWindowCoefficient r w (hbWindowLower X block) (hbWindowUpper Y block) u
        (hbRawShortColumn HU j b box selection)) ≠ 0) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b ≤ (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ∧
      (2 : ℝ) ^ a * (2 : ℝ) ^ b ≤ Y := by
  obtain ⟨s, hs, u, hu, v, hv, hsf, halpha, hbeta, hprod⟩ :=
    actualWFRow_hb_window_nonzero A e N hN P f g C T X Y HU j a b block box selection r hw hrow
  have hMu := (dyadic_long_support Y a u hu).1
  have hVv : (2 : ℝ) ^ b ≤ v := by exact_mod_cast (mem_Ico.mp hv).1
  have hMV : (2 : ℝ) ^ a * (2 : ℝ) ^ b ≤ (u : ℝ) * v := by gcongr
  have huv0 : 0 < u * v := by
    have hu0 := (mem_Icc.mp (mem_filter.mp hu).1).1
    have hv0 := (Nat.two_pow_pos b).trans_le (mem_Ico.mp hv).1
    exact Nat.mul_pos hu0 hv0
  have hfull := dyadicSlice_positive_bounds _ hprod huv0
  constructor
  · exact hMV.trans (by exact_mod_cast hfull.2.le)
  · exact hMV.trans (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hprod).1).2)

theorem actualWFRow_hb_window_scale_lower {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (f g : ArithmeticFunction ℂ) (C T : Finset ℕ) (X Y HU j a b block : ℕ)
    (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length))
    (r : ℕ) {w : ℝ} (hw : 0 < w)
    (hrow : actualWFRow A e N hN P f g C (dyadicSlice (Icc 1 Y) a) T
      (Icc 1 ⌊2 * (2 : ℝ) ^ b⌋₊) (fun u => (hbBoxLeft HU j box selection u : ℂ))
      (fun u => smoothProductWindowCoefficient r w (hbWindowLower X block) (hbWindowUpper Y block) u
        (hbRawShortColumn HU j b box selection)) ≠ 0) :
    (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ≤ 8 * (2 : ℝ) ^ a * (2 : ℝ) ^ b := by
  obtain ⟨s, hs, u, hu, v, hv, hsf, halpha, hbeta, hprod⟩ :=
    actualWFRow_hb_window_nonzero A e N hN P f g C T X Y HU j a b block box selection r hw hrow
  have huhi := (dyadic_long_support Y a u hu).2
  have hvhi : (v : ℝ) ≤ 2 * (2 : ℝ) ^ b := by
    exact_mod_cast (by simpa only [pow_succ, mul_comm] using (mem_Ico.mp hv).2.le)
  have huv0 : 0 < u * v := Nat.mul_pos (mem_Icc.mp (mem_filter.mp hu).1).1
    ((Nat.two_pow_pos b).trans_le (mem_Ico.mp hv).1)
  have hlow : (2 : ℝ) ^ block ≤ (u : ℝ) * v := by
    exact_mod_cast (dyadicSlice_positive_bounds _ hprod huv0).1
  have hhi := mul_le_mul huhi hvhi (Nat.cast_nonneg v) (by positivity : 0 ≤ 2 * (2 : ℝ) ^ a)
  unfold Erdos287.FactorableUpper.dyadicUpper
  push_cast
  rw [pow_succ]
  nlinarith only [hlow, hhi]

theorem raw_ideal_long_scales {x M V Videal : ℝ}
    (hM : 0 ≤ M) (hVideal : 0 < Videal) (hproduct : M * V ≤ x)
    (hproduct' : x ≤ 8 * M * V) (hV : Videal ≤ 2 * V) (hV' : V ≤ 256 * Videal) :
    M ≤ 2 * (x / Videal) ∧ x / Videal ≤ 2048 * M := by
  constructor
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ hVideal).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hV hM, hproduct]
  · apply (div_le_iff₀ hVideal).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hV' hM, hproduct']

end
end Erdos287.ClassicalDI.SharedShort.HB
