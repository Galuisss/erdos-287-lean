import Erdos287.RootDistributionReduction.HBSeparated

namespace Erdos287.PairPrimeMoment

noncomputable section

def boxFactorExponent {r : ℕ} (x : ℝ) (box : Fin r → ℕ) (i : Fin r) : ℝ :=
  (box i : ℝ) * Real.log 2 / Real.log x

def boxGroupingError (x : ℝ) (r : ℕ) : ℝ := (r + 1 : ℕ) * HeathBrown.dyadicError x

theorem boxFactorExponent_sum {r : ℕ} (x : ℝ) (box : Fin r → ℕ) :
    (∑ i, boxFactorExponent x box i) = Real.log (factorBoxLower box) / Real.log x := by
  unfold boxFactorExponent
  rw [← Finset.sum_div]
  congr 1
  unfold factorBoxLower
  simp only [Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.log_prod (fun i hi ↦ (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne')]
  simp only [Real.log_pow]

theorem factorBoxLower_pos {r : ℕ} (box : Fin r → ℕ) : 0 < factorBoxLower box :=
  Finset.prod_pos (fun i hi ↦ Nat.two_pow_pos _)

theorem boxFactorExponent_bounds {r m : ℕ} {x : ℝ} (hx : 1 < x)
    (f : Fin r → ArithmeticFunction ℝ) (box : Fin r → ℕ)
    (hm : (∏ i, dyadicArithmeticFactor (f i) (box i)) m ≠ 0)
    (hmlo : x / 2 ≤ m) (hmhi : (m : ℝ) ≤ x) :
    1 - boxGroupingError x r ≤ (∑ i, boxFactorExponent x box i) ∧
      (∑ i, boxFactorExponent x box i) ≤ 1 := by
  have hbound := dyadic_product_support f box hm
  have hL0 : (0 : ℝ) < factorBoxLower box := by exact_mod_cast factorBoxLower_pos box
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hLx : (factorBoxLower box : ℝ) ≤ x := (by exact_mod_cast hbound.1 : (factorBoxLower box : ℝ) ≤ m).trans hmhi
  have hmbound : (m : ℝ) ≤ (factorBoxLower box : ℝ) * (2 : ℝ) ^ r := by exact_mod_cast hbound.2
  have hxL : x ≤ (2 : ℝ) ^ (r + 1) * (factorBoxLower box : ℝ) := by
    rw [pow_succ]
    nlinarith only [hmlo, hmbound]
  have hlogL := Real.log_le_log hx0 hxL
  rw [Real.log_mul (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne' hL0.ne', Real.log_pow] at hlogL
  rw [boxFactorExponent_sum]
  constructor
  · apply (le_div_iff₀ hlog).mpr
    have heq : (1 - boxGroupingError x r) * Real.log x = Real.log x - (r + 1 : ℕ) * Real.log 2 := by
      unfold boxGroupingError HeathBrown.dyadicError
      field_simp
    rw [heq]
    linarith only [hlogL]
  · exact (div_le_one hlog).mpr (Real.log_le_log hL0 hLx)

/-- The selected coordinates depend only on the dyadic factor box. Every
active box has the Type I/II length alternative with an explicit width loss. -/
theorem hb_active_box_typeI_or_typeII {s : Finset ℕ} {b j m : ℕ} {σ : ℝ}
    (hσ : 7 / 24 ≤ σ) (hj : 1 ≤ j)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff b) j).length → ℕ)
    (hm : m ∈ dyadicSlice s b)
    (hactive : (∏ i, dyadicArithmeticFactor (HeathBrown.factors (dyadicHBCutoff b) j)[i.val] (box i)) m ≠ 0) :
    (∃ i, j ≤ i.val ∧ σ ≤ boxFactorExponent (FactorableUpper.dyadicUpper b) box i) ∨
      ∃ t : Finset (Fin (HeathBrown.factors (dyadicHBCutoff b) j).length),
        1 - 3 * σ - boxGroupingError (FactorableUpper.dyadicUpper b) (HeathBrown.factors (dyadicHBCutoff b) j).length ≤
          ∑ i ∈ t, boxFactorExponent (FactorableUpper.dyadicUpper b) box i ∧
        (∑ i ∈ t, boxFactorExponent (FactorableUpper.dyadicUpper b) box i) ≤
          1 / 4 + boxGroupingError (FactorableUpper.dyadicUpper b) (HeathBrown.factors (dyadicHBCutoff b) j).length := by
  classical
  let x : ℝ := FactorableUpper.dyadicUpper b
  let r := (HeathBrown.factors (dyadicHBCutoff b) j).length
  have hx : 1 < x := by
    have hh : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    dsimp [x, FactorableUpper.dyadicUpper]
    rw [pow_succ]
    exact_mod_cast (show 1 < 2 ^ b * 2 by omega)
  have hxlog : 0 < Real.log x := Real.log_pos hx
  have hm0 : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hz
    subst m
    exact hactive ArithmeticFunction.map_zero
  have hb := (Finset.mem_filter.mp hm).2
  have hmlo : x / 2 ≤ m := by
    have hh : (2 : ℝ) ^ b ≤ m := by
      exact_mod_cast (hb ▸ (Nat.pow_log_le_self 2 hm0.ne') : 2 ^ b ≤ m)
    dsimp [x, FactorableUpper.dyadicUpper]
    push_cast
    rw [pow_succ]
    nlinarith only [hh]
  have hmhi : (m : ℝ) ≤ x := by
    have hh := FactorableUpper.lt_dyadicUpper m
    rw [hb] at hh
    dsimp [x]
    exact_mod_cast hh.le
  have hbounds := boxFactorExponent_bounds hx _ box hactive hmlo hmhi
  have herr : 0 ≤ HeathBrown.dyadicError x := div_nonneg (Real.log_nonneg (by norm_num)) hxlog.le
  have hε : 0 ≤ boxGroupingError x r := mul_nonneg (by positivity) herr
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin r)), 0 ≤ boxFactorExponent x box i := by
    intro i hi
    exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))) hxlog.le
  have hμ : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      i ∈ (Finset.univ.filter (fun i : Fin r ↦ i.val < j)) → boxFactorExponent x box i ≤ 1 / 4 + boxGroupingError x r := by
    intro i hi him
    have hij := (Finset.mem_filter.mp him).2
    have hshort := dyadic_product_short_lower (fun a ↦ (HeathBrown.factors (dyadicHBCutoff b) j)[a.val])
      box hactive i (fun n hn ↦ by
        have hfi : (HeathBrown.factors (dyadicHBCutoff b) j)[i.val] = HeathBrown.moebiusTrunc (dyadicHBCutoff b) := by
          simp [HeathBrown.factors, hij]
        rw [hfi, HeathBrown.moebiusTrunc_apply, ite_eq_right (not_le_of_gt hn)])
    have hshortR : (2 : ℝ) ^ box i ≤ (dyadicHBCutoff b : ℝ) := by exact_mod_cast hshort
    have hlogshort := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ box i) hshortR
    rw [Real.log_pow] at hlogshort
    have hcut := HeathBrown.ceil_cutoff_log_bound hx
    have he : HeathBrown.dyadicError x ≤ boxGroupingError x r := by
      unfold boxGroupingError
      exact le_mul_of_one_le_left herr (by exact_mod_cast Nat.succ_pos r)
    exact (div_le_div_of_nonneg_right hlogshort hxlog.le).trans (hcut.trans (by linarith only [he]))
  have hsplit := HeathBrown.typeI_or_typeII_perturbed Finset.univ
    (Finset.univ.filter (fun i : Fin r ↦ i.val < j)) (boxFactorExponent x box) hσ hε hw hbounds.1 hbounds.2 hμ
  simpa only [Finset.mem_univ, Finset.mem_filter, true_and, not_lt, exists_prop, Finset.subset_univ] using hsplit

def hbBoxTypeI (σ : ℝ) (b j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff b) j).length → ℕ) : Prop :=
  ∃ i, j ≤ i.val ∧ σ ≤ boxFactorExponent (FactorableUpper.dyadicUpper b) box i

def hbBoxTypeII (σ : ℝ) (b j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff b) j).length → ℕ) : Prop :=
  ∃ t : Finset (Fin (HeathBrown.factors (dyadicHBCutoff b) j).length),
    1 - 3 * σ - boxGroupingError (FactorableUpper.dyadicUpper b) (HeathBrown.factors (dyadicHBCutoff b) j).length ≤
      ∑ i ∈ t, boxFactorExponent (FactorableUpper.dyadicUpper b) box i ∧
    (∑ i ∈ t, boxFactorExponent (FactorableUpper.dyadicUpper b) box i) ≤
      1 / 4 + boxGroupingError (FactorableUpper.dyadicUpper b) (HeathBrown.factors (dyadicHBCutoff b) j).length

def hbBoxSelection (σ : ℝ) (b j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff b) j).length → ℕ) :
    Finset (Fin (HeathBrown.factors (dyadicHBCutoff b) j).length) := by
  classical
  exact if hI : hbBoxTypeI σ b j box then {Classical.choose hI} else
    if hII : hbBoxTypeII σ b j box then Classical.choose hII else ∅

theorem hbBoxSelection_spec {s : Finset ℕ} {b j m : ℕ} {σ : ℝ} (hσ : 7 / 24 ≤ σ) (hj : 1 ≤ j)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff b) j).length → ℕ) (hm : m ∈ dyadicSlice s b)
    (hactive : (∏ i, dyadicArithmeticFactor (HeathBrown.factors (dyadicHBCutoff b) j)[i.val] (box i)) m ≠ 0) :
    (∃ i, hbBoxSelection σ b j box = {i} ∧ j ≤ i.val ∧
      σ ≤ boxFactorExponent (FactorableUpper.dyadicUpper b) box i) ∨
      (1 - 3 * σ - boxGroupingError (FactorableUpper.dyadicUpper b) (HeathBrown.factors (dyadicHBCutoff b) j).length ≤
        ∑ i ∈ hbBoxSelection σ b j box, boxFactorExponent (FactorableUpper.dyadicUpper b) box i) ∧
      (∑ i ∈ hbBoxSelection σ b j box, boxFactorExponent (FactorableUpper.dyadicUpper b) box i) ≤
        1 / 4 + boxGroupingError (FactorableUpper.dyadicUpper b) (HeathBrown.factors (dyadicHBCutoff b) j).length := by
  classical
  have hsplit := hb_active_box_typeI_or_typeII hσ hj box hm hactive
  by_cases hI : hbBoxTypeI σ b j box
  · left
    refine ⟨Classical.choose hI, ?_, (Classical.choose_spec hI).1, (Classical.choose_spec hI).2⟩
    simp only [hbBoxSelection, dite_eq_left hI]
  · have hII : hbBoxTypeII σ b j box := hsplit.resolve_left hI
    right
    simpa only [hbBoxSelection, dite_eq_right hI, dite_eq_left hII] using Classical.choose_spec hII

theorem hbBoxGroupingError_le_nine {x : ℝ} (hx : 1 < x) {j : ℕ} (hj : 1 ≤ j) (hj4 : j ≤ 4) (U : ℕ) :
    boxGroupingError x (HeathBrown.factors U j).length ≤ 9 * HeathBrown.dyadicError x := by
  unfold boxGroupingError
  rw [HeathBrown.factors_length U hj]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos hx).le)
  exact_mod_cast (show 2 * j + 1 ≤ 9 by omega)

/-- Fully specified independent convolution expansion, with one fixed
Type I/II selection for each genuine factor box. -/
theorem dyadicFactorBlock_eq_canonical_separated_boxes (s : Finset ℕ) (w : ℕ → ℂ) (b j : ℕ)
    (hj : 1 ≤ j) (σ : ℝ) :
    dyadicFactorBlock s w b j =
      ∑ box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff b) j).length (s.sup id),
        ∑ p ∈ productPairDomain (dyadicSlice s b),
          (hbBoxLeft (dyadicHBCutoff b) j box (hbBoxSelection σ b j box) p.1 : ℂ) *
            (hbBoxRight (dyadicHBCutoff b) j box (hbBoxSelection σ b j box) p.2 : ℂ) * w (p.1 * p.2) :=
  dyadicFactorBlock_eq_separated_boxes s w b j hj (hbBoxSelection σ b j)

end

end Erdos287.PairPrimeMoment
