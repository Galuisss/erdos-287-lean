import Erdos287.RootDistributionReduction.HBBoxGrouping

namespace Erdos287.PairPrimeMoment

noncomputable section

def hbBoxOuterSelection (σ : ℝ) (b j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff b) j).length → ℕ) :
    Finset (Fin (HeathBrown.factors (dyadicHBCutoff b) j).length) := by
  classical
  exact if hbBoxTypeI σ b j box then hbBoxSelection σ b j box else (hbBoxSelection σ b j box)ᶜ

def activeFactorBoxes (s : Finset ℕ) (b j : ℕ) :
    Finset (Fin (HeathBrown.factors (dyadicHBCutoff b) j).length → ℕ) := by
  classical
  exact (factorBoxVectors (HeathBrown.factors (dyadicHBCutoff b) j).length (s.sup id)).filter fun box ↦
    ∃ m ∈ dyadicSlice s b,
      (∏ i, dyadicArithmeticFactor (HeathBrown.factors (dyadicHBCutoff b) j)[i.val] (box i)) m ≠ 0

theorem dyadicFactorBlock_eq_active_separated_boxes (s : Finset ℕ) (w : ℕ → ℂ) (b j : ℕ)
    (hj : 1 ≤ j) (σ : ℝ) :
    dyadicFactorBlock s w b j =
      ∑ box ∈ activeFactorBoxes s b j,
        ∑ p ∈ productPairDomain (dyadicSlice s b),
          (hbBoxLeft (dyadicHBCutoff b) j box (hbBoxOuterSelection σ b j box) p.1 : ℂ) *
            (hbBoxRight (dyadicHBCutoff b) j box (hbBoxOuterSelection σ b j box) p.2 : ℂ) * w (p.1 * p.2) := by
  classical
  rw [dyadicFactorBlock_eq_separated_boxes s w b j hj (hbBoxOuterSelection σ b j)]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro box hbox hinactive
  have hnot : ¬∃ m ∈ dyadicSlice s b,
      (∏ i, dyadicArithmeticFactor (HeathBrown.factors (dyadicHBCutoff b) j)[i.val] (box i)) m ≠ 0 := by
    intro hh
    exact hinactive (Finset.mem_filter.mpr ⟨hbox, hh⟩)
  rw [← convolution_weighted_sum_eq_pairs]
  apply Finset.sum_eq_zero
  intro m hm
  have hz : (∏ i, dyadicArithmeticFactor (HeathBrown.factors (dyadicHBCutoff b) j)[i.val] (box i)) m = 0 := by
    by_contra hne
    exact hnot ⟨m, hm, hne⟩
  rw [hb_box_product_split _ _ box (hbBoxOuterSelection σ b j box)] at hz
  rw [hz, Complex.ofReal_zero, zero_mul]

def boxSelectedLower {r : ℕ} (box : Fin r → ℕ) (t : Finset (Fin r)) : ℕ := ∏ i ∈ t, 2 ^ box i

theorem boxFactorExponent_partial_sum {r : ℕ} (x : ℝ) (box : Fin r → ℕ) (t : Finset (Fin r)) :
    (∑ i ∈ t, boxFactorExponent x box i) = Real.log (boxSelectedLower box t) / Real.log x := by
  unfold boxFactorExponent
  rw [← Finset.sum_div]
  congr 1
  unfold boxSelectedLower
  simp only [Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.log_prod (fun i hi ↦ (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne')]
  simp only [Real.log_pow]

theorem boxSelectedLower_eq_rpow {r : ℕ} {x : ℝ} (hx : 1 < x)
    (box : Fin r → ℕ) (t : Finset (Fin r)) :
    x ^ (∑ i ∈ t, boxFactorExponent x box i) = (boxSelectedLower box t : ℝ) := by
  have hL0 : (0 : ℝ) < boxSelectedLower box t := by
    exact_mod_cast (Finset.prod_pos (fun i hi ↦ Nat.two_pow_pos (box i)))
  rw [boxFactorExponent_partial_sum, Real.rpow_def_of_pos (by linarith : 0 < x), mul_comm (Real.log x),
    div_mul_cancel₀ _ (Real.log_pos hx).ne', Real.exp_log hL0]

theorem boxedConvolution_support_power {r u : ℕ} {x : ℝ} (hx : 1 < x)
    (f : Fin r → ArithmeticFunction ℝ) (box : Fin r → ℕ) (t : Finset (Fin r))
    (hu : (∏ i ∈ t, dyadicArithmeticFactor (f i) (box i)) u ≠ 0) :
    x ^ (∑ i ∈ t, boxFactorExponent x box i) ≤ u ∧
      (u : ℝ) ≤ (2 : ℝ) ^ t.card * x ^ (∑ i ∈ t, boxFactorExponent x box i) := by
  have hbound := dyadic_selected_product_support t f box hu
  rw [boxSelectedLower_eq_rpow hx]
  exact ⟨by exact_mod_cast hbound.1, by exact_mod_cast hbound.2.trans_eq (Nat.mul_comm _ _)⟩

/-- The actual row orientation places a long factor outside and, in Type II,
the selected short product inside. Its convolution support has explicit lengths. -/
theorem hb_active_box_oriented_lengths {s : Finset ℕ} {b j u v : ℕ} {σ : ℝ}
    (hσ : 7 / 24 ≤ σ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    {box : Fin (HeathBrown.factors (dyadicHBCutoff b) j).length → ℕ}
    (hbox : box ∈ activeFactorBoxes s b j)
    (hu : hbBoxLeft (dyadicHBCutoff b) j box (hbBoxOuterSelection σ b j box) u ≠ 0)
    (hv : hbBoxRight (dyadicHBCutoff b) j box (hbBoxOuterSelection σ b j box) v ≠ 0) :
    (∃ i, hbBoxOuterSelection σ b j box = {i} ∧ j ≤ i.val ∧
      (FactorableUpper.dyadicUpper b : ℝ) ^ σ ≤ u) ∨
      ∃ ν : ℝ,
        1 - 3 * σ - boxGroupingError (FactorableUpper.dyadicUpper b) (HeathBrown.factors (dyadicHBCutoff b) j).length ≤ ν ∧
        ν ≤ 1 / 4 + boxGroupingError (FactorableUpper.dyadicUpper b) (HeathBrown.factors (dyadicHBCutoff b) j).length ∧
        (FactorableUpper.dyadicUpper b : ℝ) ^ ν ≤ v ∧
        (v : ℝ) ≤ 256 * (FactorableUpper.dyadicUpper b : ℝ) ^ ν := by
  classical
  obtain ⟨m, hm, hactive⟩ := (Finset.mem_filter.mp hbox).2
  have hx : (1 : ℝ) < FactorableUpper.dyadicUpper b := by
    have hh : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    unfold FactorableUpper.dyadicUpper
    rw [pow_succ]
    exact_mod_cast (show 1 < 2 ^ b * 2 by omega)
  by_cases hI : hbBoxTypeI σ b j box
  · left
    let i := Classical.choose hI
    have hi := Classical.choose_spec hI
    have hselection : hbBoxOuterSelection σ b j box = {i} := by
      simp only [hbBoxOuterSelection, ite_eq_left hI, hbBoxSelection, dite_eq_left hI]
      rfl
    refine ⟨i, hselection, hi.1, ?_⟩
    have hnonzero : (∏ a ∈ ({i} : Finset (Fin (HeathBrown.factors (dyadicHBCutoff b) j).length)),
        dyadicArithmeticFactor (HeathBrown.factors (dyadicHBCutoff b) j)[a.val] (box a)) u ≠ 0 := by
      simpa only [hbBoxLeft, hselection] using hu
    have hsupport := (boxedConvolution_support_power hx _ box {i} hnonzero).1
    simp only [Finset.sum_singleton] at hsupport
    exact (Real.rpow_le_rpow_of_exponent_le hx.le hi.2).trans hsupport
  · right
    have hspec := hbBoxSelection_spec hσ hj box hm hactive
    have hnot : ¬∃ i, hbBoxSelection σ b j box = {i} ∧ j ≤ i.val ∧
        σ ≤ boxFactorExponent (FactorableUpper.dyadicUpper b) box i := by
      rintro ⟨i, hi, hij, hwi⟩
      exact hI ⟨i, hij, hwi⟩
    have hbounds := hspec.resolve_left hnot
    have hinner : (hbBoxOuterSelection σ b j box)ᶜ = hbBoxSelection σ b j box := by
      simp only [hbBoxOuterSelection, ite_eq_right hI, compl_compl]
    have hnonzero : (∏ a ∈ hbBoxSelection σ b j box,
        dyadicArithmeticFactor (HeathBrown.factors (dyadicHBCutoff b) j)[a.val] (box a)) v ≠ 0 := by
      simpa only [hbBoxRight, hinner] using hv
    have hsupport := boxedConvolution_support_power hx _ box (hbBoxSelection σ b j box) hnonzero
    have hcard : (hbBoxSelection σ b j box).card ≤ 8 := by
      apply (Finset.card_le_univ _).trans
      rw [Fintype.card_fin, HeathBrown.factors_length _ hj]
      omega
    have htwo : (2 : ℝ) ^ (hbBoxSelection σ b j box).card ≤ 256 := by
      calc
        _ ≤ (2 : ℝ) ^ 8 := pow_le_pow_right₀ (by norm_num) hcard
        _ = _ := by norm_num
    exact ⟨_, hbounds.1, hbounds.2, hsupport.1, hsupport.2.trans
      (mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ FactorableUpper.dyadicUpper b) _))⟩

theorem factorBoxVectors_card (r B : ℕ) :
    (factorBoxVectors r B).card = (Nat.log 2 B + 1) ^ r := by
  simp only [factorBoxVectors, Fintype.card_piFinset, Finset.card_range, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem activeFactorBoxes_card_le (s : Finset ℕ) (b j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4) :
    (activeFactorBoxes s b j).card ≤ (Nat.log 2 (s.sup id) + 1) ^ 8 := by
  apply (Finset.card_filter_le _ _).trans
  rw [factorBoxVectors_card, HeathBrown.factors_length _ hj]
  exact Nat.pow_le_pow_right (by omega) (by omega : 2 * j ≤ 8)

attribute [local irreducible] M26 sieveDimension

theorem hbBoxGroupingError_M26 {x : ℝ} (hx : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    {j : ℕ} (hj : 1 ≤ j) (hj4 : j ≤ 4) (U : ℕ) :
    boxGroupingError x (HeathBrown.factors U j).length ≤ DispersionExponents.tau / 1000 := by
  have hx1 := one_lt_of_M26_quarter_le hx
  have hlog := Real.log_pos hx1
  have hlower := log_scale_lower_M26 hx
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [hh]
  apply (hbBoxGroupingError_le_nine hx1 hj hj4 U).trans
  unfold HeathBrown.dyadicError
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hlog).mpr
  norm_num [DispersionExponents.tau] at hlower ⊢
  nlinarith only [hlower, hlog2]

theorem activeFactorBoxes_scale_M26 {k : ℕ} (A : IntegerTemplate k) (i : Fin k)
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {L t b j : ℕ} (hNL : N ≤ L)
    {box : Fin (HeathBrown.factors (dyadicHBCutoff b) j).length → ℕ}
    (hbox : box ∈ activeFactorBoxes (Finset.Ioc (A.primeForm i L) t) b j) :
    (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ (FactorableUpper.dyadicUpper b : ℝ) := by
  obtain ⟨m, hm, hactive⟩ := (Finset.mem_filter.mp hbox).2
  have hinterval := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
  have hindex := (Finset.mem_filter.mp hm).2
  have hmhi := FactorableUpper.lt_dyadicUpper m
  rw [hindex] at hmhi
  have hLm : L ≤ m := (SinglePrimeMoment.primeForm_gt_variable A i L).le.trans hinterval.1.le
  exact hN.trans (hNL.trans (by exact_mod_cast hLm.trans hmhi.le))

end

end Erdos287.PairPrimeMoment
