import Erdos287.ClassicalDI.SharedShort.HB.Columns

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- Enumerate the original short factors with a maximal original box first. -/
theorem exists_max_first_enumeration {r : ℕ} (box : Fin r → ℕ)
    (selection : Finset (Fin r)) (hshort : selectionᶜ.Nonempty) (hr : r ≤ 8) :
    ∃ k ≤ 7, ∃ e : Fin (k + 1) ≃ ↥(selectionᶜ),
      ∀ i, box (e i).val ≤ box (e 0).val := by
  let k := selectionᶜ.card - 1
  have hpos : 0 < selectionᶜ.card := card_pos.mpr hshort
  have hc : selectionᶜ.card = k + 1 := by
    dsimp only [k]
    omega
  let e₀ : Fin (k + 1) ≃ ↥(selectionᶜ) := (selectionᶜ.equivFinOfCardEq hc).symm
  obtain ⟨j, hj, hmax⟩ := selectionᶜ.exists_max_image box hshort
  let jm : ↥(selectionᶜ) := ⟨j, hj⟩
  let e := (Equiv.swap (0 : Fin (k + 1)) (e₀.symm jm)).trans e₀
  have he : e 0 = jm := by simp only [e, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]
  have hk : k ≤ 7 := by
    have hh : selectionᶜ.card ≤ r := (card_le_univ _).trans_eq (by simp)
    omega
  refine ⟨k, hk, e, ?_⟩
  intro i
  rw [he]
  exact hmax (e i).val (e i).property

/-- The HB arity is inherited from the original order, at most four. -/
theorem exists_hb_max_first_enumeration (HU j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length))
    (hshort : selectionᶜ.Nonempty) :
    ∃ k ≤ 7, ∃ e : Fin (k + 1) ≃ ↥(selectionᶜ),
      ∀ i, box (e i).val ≤ box (e 0).val := by
  apply exists_max_first_enumeration box selection hshort
  rw [HeathBrown.factors_length HU hj]
  omega

theorem hb_short_factors_nonempty (HU j v : ℕ)
    (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length))
    (hv : hbBoxRight HU j box selection v ≠ 0) (hv1 : v ≠ 1) :
    selectionᶜ.Nonempty := by
  by_contra hn
  have hh : selectionᶜ = ∅ := not_nonempty_iff_eq_empty.mp hn
  apply hv
  simp [hbBoxRight, hh, hv1]

/-- The two short-factor scale comparisons come from the original convolution support. -/
theorem hb_short_factor_scale_bounds {k : ℕ} (HU j b v : ℕ)
    (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length))
    (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hv : hbBoxRight HU j box selection v ≠ 0)
    (hvb : v ∈ Ico (2 ^ b) (2 ^ (b + 1))) :
    (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * (2 : ℝ) ^ b ∧
      (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val := by
  have hh := dyadic_selected_product_support selectionᶜ
    (fun i : Fin (HeathBrown.factors HU j).length => (HeathBrown.factors HU j)[i.val]) box hv
  have hp : (∏ i, (2 : ℝ) ^ box (e i).val) = ∏ i ∈ selectionᶜ, (2 : ℝ) ^ box i := by
    rw [e.prod_comp (fun i : ↥(selectionᶜ) => (2 : ℝ) ^ box i.val)]
    exact prod_coe_sort selectionᶜ (fun i => (2 : ℝ) ^ box i)
  have hc : selectionᶜ.card = k + 1 := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using (Fintype.card_congr e).symm
  have hlo : (∏ i ∈ selectionᶜ, (2 : ℝ) ^ box i) ≤ v := by exact_mod_cast hh.1
  have hhi : (v : ℝ) ≤ (∏ i ∈ selectionᶜ, (2 : ℝ) ^ box i) * (2 : ℝ) ^ selectionᶜ.card := by
    exact_mod_cast hh.2
  have hvlo : (2 : ℝ) ^ b ≤ v := by exact_mod_cast (mem_Ico.mp hvb).1
  have hvhi : (v : ℝ) ≤ 2 * (2 : ℝ) ^ b := by
    exact_mod_cast (by simpa only [pow_succ, mul_comm] using (mem_Ico.mp hvb).2.le)
  rw [hp]
  constructor
  · exact hlo.trans hvhi
  · exact hvlo.trans (hhi.trans_eq (by rw [hc]; ring))

theorem exists_hb_short_factor_data (HU j b v : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length))
    (hv : hbBoxRight HU j box selection v ≠ 0) (hv1 : v ≠ 1)
    (hvb : v ∈ Ico (2 ^ b) (2 ^ (b + 1))) :
    ∃ k ≤ 7, ∃ e : Fin (k + 1) ≃ ↥(selectionᶜ),
      (∀ i, box (e i).val ≤ box (e 0).val) ∧
      (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * (2 : ℝ) ^ b ∧
      (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val := by
  obtain ⟨k, hk, e, hmax⟩ := exists_hb_max_first_enumeration HU j hj hj4 box selection
    (hb_short_factors_nonempty HU j v box selection hv hv1)
  exact ⟨k, hk, e, hmax, hb_short_factor_scale_bounds HU j b v box selection e hv hvb⟩

end
end Erdos287.ClassicalDI.SharedShort.HB
