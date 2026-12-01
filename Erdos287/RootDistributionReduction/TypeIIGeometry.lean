import Erdos287.RootDistributionReduction.HBBoxLengths
import Erdos287.RootDistributionReduction.TypeIILabels
import Erdos287.RootDistributionReduction.Endpoints

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset

/-- On an actual Type II box, the inner convolution is the selected short
product of the fixed individual factor boxes. -/
theorem hb_typeII_inner_lengths {s : Finset ℕ} {b j v : ℕ} {σ : ℝ}
    (hσ : 7 / 24 ≤ σ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    {box : Fin (HeathBrown.factors (dyadicHBCutoff b) j).length → ℕ}
    (hbox : box ∈ activeFactorBoxes s b j) (hII : ¬hbBoxTypeI σ b j box)
    (hv : hbBoxRight (dyadicHBCutoff b) j box (hbBoxOuterSelection σ b j box) v ≠ 0) :
    ∃ ν : ℝ,
      1 - 3 * σ - boxGroupingError (FactorableUpper.dyadicUpper b) (HeathBrown.factors (dyadicHBCutoff b) j).length ≤ ν ∧
      ν ≤ 1 / 4 + boxGroupingError (FactorableUpper.dyadicUpper b) (HeathBrown.factors (dyadicHBCutoff b) j).length ∧
      (FactorableUpper.dyadicUpper b : ℝ) ^ ν ≤ v ∧
      (v : ℝ) ≤ 256 * (FactorableUpper.dyadicUpper b : ℝ) ^ ν := by
  classical
  obtain ⟨m, hm, hactive⟩ := (mem_filter.mp hbox).2
  have hx : (1 : ℝ) < FactorableUpper.dyadicUpper b := by
    have hh : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    unfold FactorableUpper.dyadicUpper
    rw [pow_succ]
    exact_mod_cast (show 1 < 2 ^ b * 2 by omega)
  have hspec := hbBoxSelection_spec hσ hj box hm hactive
  have hnot : ¬∃ i, hbBoxSelection σ b j box = {i} ∧ j ≤ i.val ∧
      σ ≤ boxFactorExponent (FactorableUpper.dyadicUpper b) box i := by
    rintro ⟨i, hi, hij, hwi⟩
    exact hII ⟨i, hij, hwi⟩
  have hbounds := hspec.resolve_left hnot
  have hinner : (hbBoxOuterSelection σ b j box)ᶜ = hbBoxSelection σ b j box := by
    simp only [hbBoxOuterSelection, ite_eq_right hII, compl_compl]
  have hnonzero : (∏ a ∈ hbBoxSelection σ b j box,
      dyadicArithmeticFactor (HeathBrown.factors (dyadicHBCutoff b) j)[a.val] (box a)) v ≠ 0 := by
    simpa only [hbBoxRight, hinner] using hv
  have hsupport := boxedConvolution_support_power hx _ box (hbBoxSelection σ b j box) hnonzero
  have hcard : (hbBoxSelection σ b j box).card ≤ 8 := by
    apply (card_le_univ _).trans
    rw [Fintype.card_fin, HeathBrown.factors_length _ hj]
    omega
  have htwo : (2 : ℝ) ^ (hbBoxSelection σ b j box).card ≤ 256 := by
    calc
      _ ≤ (2 : ℝ) ^ 8 := pow_le_pow_right₀ (by norm_num) hcard
      _ = _ := by norm_num
  exact ⟨_, hbounds.1, hbounds.2, hsupport.1, hsupport.2.trans
    (mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg (by linarith only [hx]) _))⟩

/-- Crude positive powers used only for the geometric B5 domain constraints. -/
theorem typeII_inner_power_bounds {N x v V σ ε ν : ℝ}
    (hN : 1 ≤ N) (hxlo : N ≤ x) (hxhi : x ≤ N ^ (101 / 100 : ℝ))
    (hconst : 512 ≤ N ^ (1 / 1000 : ℝ))
    (hσ : σ ≤ 301 / 1000) (hε : ε ≤ 1 / 1000000)
    (hνlo : 1 - 3 * σ - ε ≤ ν) (hνhi : ν ≤ 1 / 4 + ε)
    (hvlo : x ^ ν ≤ v) (hvhi : v ≤ 256 * x ^ ν)
    (hVlo : V ≤ v) (hVhi : v ≤ 2 * V) :
    N ^ (2 / 25 : ℝ) ≤ V ∧ v ≤ N ^ (3 / 10 : ℝ) := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hx0 : 0 ≤ x := hN0.le.trans hxlo
  have hν0 : 0 ≤ ν := by linarith only [hσ, hε, hνlo]
  have hνL : 9 / 100 ≤ ν := by linarith only [hσ, hε, hνlo]
  have hνU : ν ≤ 13 / 50 := by linarith only [hε, hνhi]
  have hlogL : N ^ (9 / 100 : ℝ) ≤ v := calc
    _ ≤ N ^ ν := Real.rpow_le_rpow_of_exponent_le hN hνL
    _ ≤ x ^ ν := Real.rpow_le_rpow hN0.le hxlo hν0
    _ ≤ v := hvlo
  have hsmall : (2 : ℝ) ≤ N ^ (1 / 100 : ℝ) := by
    apply (show (2 : ℝ) ≤ 512 by norm_num).trans
    exact hconst.trans (Real.rpow_le_rpow_of_exponent_le hN (by norm_num))
  have hlower : N ^ (2 / 25 : ℝ) ≤ V := by
    have hmul := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hN0.le (2 / 25 : ℝ))
    have heq : N ^ (2 / 25 : ℝ) * N ^ (1 / 100 : ℝ) = N ^ (9 / 100 : ℝ) := by
      rw [← Real.rpow_add hN0]; norm_num
    rw [heq] at hmul
    have hVnon : 0 ≤ V := by linarith only [hlogL, hVhi, Real.rpow_nonneg hN0.le (9 / 100 : ℝ)]
    nlinarith only [hmul, hlogL, hVhi]
  refine ⟨hlower, ?_⟩
  have hx1 : 1 ≤ x := hN.trans hxlo
  calc
    v ≤ 256 * x ^ ν := hvhi
    _ ≤ N ^ (1 / 1000 : ℝ) * (N ^ (101 / 100 : ℝ)) ^ (13 / 50 : ℝ) := by
      apply mul_le_mul (le_trans (by norm_num : (256 : ℝ) ≤ 512) hconst)
        ((Real.rpow_le_rpow_of_exponent_le hx1 hνU).trans
          (Real.rpow_le_rpow hx0 hxhi (by norm_num))) (Real.rpow_nonneg hx0 _) (by positivity)
    _ = N ^ ((1 / 1000 : ℝ) + (101 / 100) * (13 / 50)) := by
      rw [← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)

 theorem typeII_product_box_geometry {N A M V u v : ℝ}
    (hN : 1 ≤ N) (hconst : 512 ≤ N ^ (1 / 1000 : ℝ))
    (hA : 1 ≤ A) (hfixed : 4 * A ≤ N ^ (1 / 1000 : ℝ))
    (hV : N ^ (2 / 25 : ℝ) ≤ V) (hv : v ≤ N ^ (3 / 10 : ℝ))
    (hMlo : M ≤ u) (hMhi : u ≤ 2 * M) (hVlo : V ≤ v)
    (hprodlo : N ≤ u * v) (hprodhi : u * v ≤ N ^ (1001 / 1000 : ℝ)) :
    V ≤ A * M ∧ (2 * A * M) * (2 * V) ≤ N ^ (2 : ℕ) ∧ A ≤ V := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hV0 : 0 < V := (Real.rpow_pos_of_pos hN0 _).trans_le hV
  have hv0 : 0 < v := hV0.trans_le hVlo
  have hM0 : 0 ≤ M := by
    have hu0 : 0 < u := (mul_pos_iff_of_pos_right hv0).mp (hN0.trans_le hprodlo)
    linarith only [hu0, hMhi]
  have hVupper : V ≤ N ^ (3 / 10 : ℝ) := hVlo.trans hv
  have hsize : 2 * V * v ≤ N := by
    calc
      _ ≤ 2 * N ^ (3 / 10 : ℝ) * N ^ (3 / 10 : ℝ) := by gcongr
      _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (3 / 10 : ℝ) * N ^ (3 / 10 : ℝ) := by
        gcongr
        exact (show (2 : ℝ) ≤ 512 by norm_num).trans hconst
      _ = N ^ ((1 / 1000 : ℝ) + 3 / 10 + 3 / 10) := by
        rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
      _ = N := Real.rpow_one N
  have hVM : V ≤ M := by
    by_contra hh
    have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge hh) hv0
    have hprod := mul_le_mul_of_nonneg_right hMhi hv0.le
    nlinarith only [hlt, hprod, hprodlo, hsize]
  refine ⟨hVM.trans (le_mul_of_one_le_left hM0 hA), ?_, ?_⟩
  · have hmv := mul_le_mul hMlo hVlo hV0.le (hM0.trans hMlo)
    calc
      _ = (4 * A) * (M * V) := by ring
      _ ≤ N ^ (1 / 1000 : ℝ) * (u * v) := mul_le_mul hfixed hmv (mul_nonneg hM0 hV0.le) (by positivity)
      _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (1001 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hprodhi (by positivity)
      _ = N ^ ((1 / 1000 : ℝ) + 1001 / 1000) := (Real.rpow_add hN0 _ _).symm
      _ ≤ N ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
      _ = _ := Real.rpow_natCast N 2
  · have hscale : N ^ (1 / 1000 : ℝ) ≤ N ^ (2 / 25 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    exact (show A ≤ 4 * A by linarith only [hA]).trans (hfixed.trans (hscale.trans hV))

 theorem typeII_short_box_geometry {N V S short : ℝ}
    (hN : 1 ≤ N) (hS : 0 < S) (hV : 0 ≤ V)
    (hshortlo : S ≤ short)
    (hshorthi : short ≤ V * N ^ (-DispersionExponents.tau)) :
    S ≤ V ∧ N ^ AffineDivisorMean.b5Tau / 16 ≤ V / S := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hp : 0 < N ^ DispersionExponents.tau := Real.rpow_pos_of_pos hN0 _
  have hneg : N ^ (-DispersionExponents.tau) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num [DispersionExponents.tau])
  have hSV : S ≤ V := hshortlo.trans (hshorthi.trans (mul_le_of_le_one_right hV hneg))
  have hmul := mul_le_mul_of_nonneg_right (hshortlo.trans hshorthi) hp.le
  have heq : (V * N ^ (-DispersionExponents.tau)) * N ^ DispersionExponents.tau = V := by
    rw [mul_assoc, ← Real.rpow_add hN0, neg_add_cancel, Real.rpow_zero, mul_one]
  rw [heq] at hmul
  refine ⟨hSV, ?_⟩
  have ht : N ^ AffineDivisorMean.b5Tau = N ^ DispersionExponents.tau := rfl
  rw [ht]
  have hdiv : N ^ DispersionExponents.tau ≤ V / S := (le_div_iff₀ hS).mpr (by simpa only [mul_comm] using hmul)
  exact (div_le_self hp.le (by norm_num)).trans hdiv

 theorem typeII_short_box_large {N r short S : ℝ}
    (hN : 1 ≤ N) (hconst : 16 ≤ N ^ (1 / 1000 : ℝ))
    (hr0 : 0 ≤ r) (hr : r ≤ N ^ (47 / 100 : ℝ))
    (hshort : short ≤ 2 * S) (hq : N ^ (49 / 100 : ℝ) ≤ r * short) :
    8 ≤ S := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  by_contra hnot
  have hshort16 : short < 16 := by linarith only [hshort, lt_of_not_ge hnot]
  have hrpos : 0 < r := by
    by_contra hh
    have heq : r = 0 := le_antisymm (le_of_not_gt hh) hr0
    rw [heq, zero_mul] at hq
    exact (not_le_of_gt (Real.rpow_pos_of_pos hN0 (49 / 100 : ℝ))) hq
  have hlt : r * short < N ^ (47 / 100 : ℝ) * 16 :=
    (mul_lt_mul_of_pos_left hshort16 hrpos).trans_le (mul_le_mul_of_nonneg_right hr (by norm_num))
  have hupper : N ^ (47 / 100 : ℝ) * 16 ≤ N ^ (49 / 100 : ℝ) := calc
    _ ≤ N ^ (47 / 100 : ℝ) * N ^ (1 / 1000 : ℝ) := by gcongr
    _ = N ^ ((47 / 100 : ℝ) + 1 / 1000) := (Real.rpow_add hN0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  exact (not_lt_of_ge hq) (hlt.trans_le hupper)

 theorem typeII_long_factor_bound {N E V r : ℝ}
    (hN : 1 ≤ N) (hE : E ≤ 27 / 50) (hV : N ^ (2 / 25 : ℝ) ≤ V)
    (hr : r ≤ N ^ E / (V * N ^ (-DispersionExponents.tau))) :
    r ≤ N ^ (47 / 100 : ℝ) := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hden : N ^ ((2 / 25 : ℝ) - DispersionExponents.tau) ≤ V * N ^ (-DispersionExponents.tau) := by
    rw [sub_eq_add_neg, Real.rpow_add hN0]
    exact mul_le_mul_of_nonneg_right hV (by positivity)
  calc
    r ≤ N ^ E / (V * N ^ (-DispersionExponents.tau)) := hr
    _ ≤ N ^ E / N ^ ((2 / 25 : ℝ) - DispersionExponents.tau) := by
      exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hN0 _) hden
    _ = N ^ (E - ((2 / 25 : ℝ) - DispersionExponents.tau)) := (Real.rpow_sub hN0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by norm_num [DispersionExponents.tau] at *; linarith only [hE])


 theorem typeII_factorization_scales {N E V : ℝ} (hN : 1 ≤ N) (hE : 3 / 10 ≤ E)
    (hVlo : N ^ (2 / 25 : ℝ) ≤ V) (hVhi : V ≤ N ^ (3 / 10 : ℝ)) :
    1 ≤ N ^ E / (V * N ^ (-DispersionExponents.tau)) ∧
      1 ≤ V * N ^ (-DispersionExponents.tau) ∧
      N ^ E / (V * N ^ (-DispersionExponents.tau)) * (V * N ^ (-DispersionExponents.tau)) = N ^ E := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hYlo : 1 ≤ V * N ^ (-DispersionExponents.tau) := by
    have hone : 1 ≤ N ^ ((2 / 25 : ℝ) - DispersionExponents.tau) :=
      Real.one_le_rpow hN (by norm_num [DispersionExponents.tau])
    apply hone.trans
    rw [sub_eq_add_neg, Real.rpow_add hN0]
    exact mul_le_mul_of_nonneg_right hVlo (by positivity)
  have hYpos : 0 < V * N ^ (-DispersionExponents.tau) := zero_lt_one.trans_le hYlo
  have hYhi : V * N ^ (-DispersionExponents.tau) ≤ N ^ E := by
    calc
      _ ≤ V := mul_le_of_le_one_right ((Real.rpow_pos_of_pos hN0 _).le.trans hVlo)
        (Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num [DispersionExponents.tau]))
      _ ≤ N ^ (3 / 10 : ℝ) := hVhi
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN hE
  refine ⟨(le_div_iff₀ hYpos).mpr (by simpa only [one_mul] using hYhi), hYlo,
    div_mul_cancel₀ _ hYpos.ne'⟩


 theorem typeII_cross_box_geometry {N A M V S u v : ℝ}
    (hN : 1 ≤ N) (hconst : 512 ≤ N ^ (1 / 1000 : ℝ)) (hA : 1 ≤ A)
    (hV0 : 0 ≤ V) (hv0 : 0 < v) (hSV : S ≤ V) (hVv : V ≤ v)
    (hv : v ≤ N ^ (3 / 10 : ℝ)) (hu : u ≤ 2 * M) (hprod : N ≤ u * v) :
    64 * S * V ≤ A * M := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hM0 : 0 ≤ M := by
    have hu0 : 0 < u := (mul_pos_iff_of_pos_right hv0).mp (hN0.trans_le hprod)
    linarith only [hu0, hu]
  have hVupper : V ≤ N ^ (3 / 10 : ℝ) := hVv.trans hv
  have htriple : 128 * V * V * v ≤ N := by
    calc
      _ ≤ 128 * N ^ (3 / 10 : ℝ) * N ^ (3 / 10 : ℝ) * N ^ (3 / 10 : ℝ) := by gcongr
      _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (3 / 10 : ℝ) * N ^ (3 / 10 : ℝ) * N ^ (3 / 10 : ℝ) := by
        gcongr
        exact (show (128 : ℝ) ≤ 512 by norm_num).trans hconst
      _ = N ^ ((1 / 1000 : ℝ) + 3 / 10 + 3 / 10 + 3 / 10) := by
        rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
      _ = N := Real.rpow_one N
  have hcross : 64 * V * V ≤ M := by
    by_contra hh
    have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge hh) hv0
    have hupper := mul_le_mul_of_nonneg_right hu hv0.le
    nlinarith only [htriple, hlt, hupper, hprod]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSV (by norm_num)) hV0).trans
    (hcross.trans (le_mul_of_one_le_left hM0 hA))

attribute [local irreducible] sieveDimension M26

theorem activeFactorBoxes_upper_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) {L T t b j : ℕ}
    (hTN : (T : ℝ) ≤ 10 * N) (ht : t ≤ A.primeForm i T)
    {box : Fin (HeathBrown.factors (dyadicHBCutoff b) j).length → ℕ}
    (hbox : box ∈ activeFactorBoxes (Ioc (A.primeForm i L) t) b j) :
    (FactorableUpper.dyadicUpper b : ℝ) ≤ N ^ (101 / 100 : ℝ) := by
  obtain ⟨m, hm, hactive⟩ := (mem_filter.mp hbox).2
  have hinterval := mem_Ioc.mp (mem_filter.mp hm).1
  have hindex := (mem_filter.mp hm).2
  have hm0 : 0 < m := (Nat.zero_le _).trans_lt hinterval.1
  have hxbound : FactorableUpper.dyadicUpper b ≤ 2 * m := by
    have hp := Nat.pow_log_le_self 2 hm0.ne'
    change Nat.log 2 m = b at hindex
    rw [hindex] at hp
    unfold FactorableUpper.dyadicUpper
    rw [pow_succ]
    omega
  have hconst : (2 : ℝ) ≤ N ^ (1 / 1000 : ℝ) :=
    (by norm_num : (2 : ℝ) ≤ 40000000000000).trans (arithmetic_scales_M26 A hD hN).2.2
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  calc
    (FactorableUpper.dyadicUpper b : ℝ) ≤ 2 * m := by exact_mod_cast hxbound
    _ ≤ 2 * A.primeForm i T := by gcongr; exact hinterval.2.trans ht
    _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
      mul_le_mul hconst (primeForm_endpoint_bounds_M26 A hD hN i hTN) (by positivity) (by positivity)
    _ = N ^ ((1 / 1000 : ℝ) + (1 + 1 / (10 : ℝ) ^ 18)) := (Real.rpow_add hN0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

 theorem hb_typeII_inner_power_bounds_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) {L T t b j a v : ℕ}
    (hNL : N ≤ L) (hTN : (T : ℝ) ≤ 10 * N) (ht : t ≤ A.primeForm i T)
    {σ : ℝ} (hσlo : 7 / 24 ≤ σ) (hσhi : σ ≤ 301 / 1000) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    {box : Fin (HeathBrown.factors (dyadicHBCutoff b) j).length → ℕ}
    (hbox : box ∈ activeFactorBoxes (Ioc (A.primeForm i L) t) b j)
    (hII : ¬hbBoxTypeI σ b j box)
    (hv : hbBoxRight (dyadicHBCutoff b) j box (hbBoxOuterSelection σ b j box) v ≠ 0)
    (hva : v ∈ Ico (2 ^ a) (2 ^ (a + 1))) :
    N ^ (2 / 25 : ℝ) ≤ (2 : ℝ) ^ a ∧ (v : ℝ) ≤ N ^ (3 / 10 : ℝ) := by
  have hxN := activeFactorBoxes_scale_M26 A i hN hNL hbox
  have hxlo : N ≤ (FactorableUpper.dyadicUpper b : ℝ) := by
    obtain ⟨m, hm, hactive⟩ := (mem_filter.mp hbox).2
    have hinterval := mem_Ioc.mp (mem_filter.mp hm).1
    have hindex := (mem_filter.mp hm).2
    have hmhi := FactorableUpper.lt_dyadicUpper m
    rw [hindex] at hmhi
    have hLm : L ≤ m := (primeForm_gt_variable A i L).le.trans hinterval.1.le
    exact hNL.trans (by exact_mod_cast hLm.trans hmhi.le)
  have hxhi := activeFactorBoxes_upper_M26 A hD hN i hTN ht hbox
  have hconst : (512 : ℝ) ≤ N ^ (1 / 1000 : ℝ) :=
    (by norm_num : (512 : ℝ) ≤ 40000000000000).trans (arithmetic_scales_M26 A hD hN).2.2
  have herr := hbBoxGroupingError_M26 hxN hj hj4 (dyadicHBCutoff b)
  have herrsmall : boxGroupingError (FactorableUpper.dyadicUpper b) (HeathBrown.factors (dyadicHBCutoff b) j).length ≤ 1 / 1000000 :=
    herr.trans (by norm_num [DispersionExponents.tau])
  obtain ⟨ν, hνlo, hνhi, hvlo, hvhi⟩ := hb_typeII_inner_lengths hσlo hj hj4 hbox hII hv
  apply typeII_inner_power_bounds (one_lt_of_M26_quarter_le hN).le hxlo hxhi hconst hσhi herrsmall hνlo hνhi hvlo hvhi
  · exact_mod_cast (mem_Ico.mp hva).1
  · have hle := (mem_Ico.mp hva).2.le
    rw [pow_succ, mul_comm] at hle
    exact_mod_cast hle

 theorem hb_typeII_box_geometry_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {L T t block j a c u v : ℕ}
    (hNL : N ≤ L) (hTN : (T : ℝ) ≤ 10 * N) (ht : t ≤ A.primeForm (e (.inl 0)) T)
    {σ : ℝ} (hσlo : 7 / 24 ≤ σ) (hσhi : σ ≤ 301 / 1000) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    {box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ}
    (hbox : box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block j)
    (hII : ¬hbBoxTypeI σ block j box)
    (hv : hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v ≠ 0)
    (huc : u ∈ Ico (2 ^ c) (2 ^ (c + 1))) (hva : v ∈ Ico (2 ^ a) (2 ^ (a + 1)))
    (hproduct : u * v ∈ dyadicSlice (Ioc (A.primeForm (e (.inl 0)) L) t) block) :
    (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c ∧
      (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) * (2 : ℝ) ^ (a + 1) ≤ N ^ (2 : ℕ) ∧
      A.primeSlopes (e (.inl 1)) ≤ 2 ^ a := by
  have hinner := hb_typeII_inner_power_bounds_M26 A hD hN (e (.inl 0)) hNL hTN ht hσlo hσhi hj hj4 hbox hII hv hva
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hconst : (512 : ℝ) ≤ N ^ (1 / 1000 : ℝ) :=
    (by norm_num : (512 : ℝ) ≤ 40000000000000).trans (arithmetic_scales_M26 A hD hN).2.2
  have hAj : (1 : ℝ) ≤ A.primeSlopes (e (.inl 1)) := by exact_mod_cast A.primeSlopes_pos (e (.inl 1))
  have hAjD : (A.primeSlopes (e (.inl 1)) : ℝ) ≤ A.modulus := by
    exact_mod_cast Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus (e (.inl 1)))
  have hfixed : 4 * (A.primeSlopes (e (.inl 1)) : ℝ) ≤ N ^ (1 / 1000 : ℝ) :=
    (show 4 * (A.primeSlopes (e (.inl 1)) : ℝ) ≤ 11 * A.modulus by linarith only [hAjD, hAj]).trans
      (arithmetic_scales_M26 A hD hN).2.1
  have hMlo : (2 : ℝ) ^ c ≤ u := by exact_mod_cast (mem_Ico.mp huc).1
  have hMhi : (u : ℝ) ≤ 2 * 2 ^ c := by
    have hh := (mem_Ico.mp huc).2.le
    rw [pow_succ, mul_comm] at hh
    exact_mod_cast hh
  have hVlo : (2 : ℝ) ^ a ≤ v := by exact_mod_cast (mem_Ico.mp hva).1
  have hint := mem_Ioc.mp (mem_filter.mp hproduct).1
  have hprodlo : N ≤ (u : ℝ) * v := hNL.trans (by
    have hh := (primeForm_gt_variable A (e (.inl 0)) L).le.trans hint.1.le
    exact_mod_cast hh)
  have hprodhi : (u : ℝ) * v ≤ N ^ (1001 / 1000 : ℝ) := by
    apply (show (u : ℝ) * v ≤ A.primeForm (e (.inl 0)) T by exact_mod_cast hint.2.trans ht).trans
    exact (primeForm_endpoint_bounds_M26 A hD hN (e (.inl 0)) hTN).trans
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hgeom := typeII_product_box_geometry hN1 hconst hAj hfixed hinner.1 hinner.2 hMlo hMhi hVlo hprodlo hprodhi
  refine ⟨hgeom.1, ?_, ?_⟩
  · simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hgeom.2.1
  · exact_mod_cast hgeom.2.2

/-- All six B5 geometric hypotheses follow from the actual HB box and the
literal WF supports at Y=V*N^(-tau), above the already treated BV range. -/
theorem hb_typeII_all_geometry_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {L T t block j a c b u v r short : ℕ}
    (hNL : N ≤ L) (hTN : (T : ℝ) ≤ 10 * N) (ht : t ≤ A.primeForm (e (.inl 0)) T)
    {σ : ℝ} (hσlo : 7 / 24 ≤ σ) (hσhi : σ ≤ 301 / 1000) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    {box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ}
    (hbox : box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block j)
    (hII : ¬hbBoxTypeI σ block j box)
    (hv : hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v ≠ 0)
    (huc : u ∈ Ico (2 ^ c) (2 ^ (c + 1))) (hva : v ∈ Ico (2 ^ a) (2 ^ (a + 1)))
    (hproduct : u * v ∈ dyadicSlice (Ioc (A.primeForm (e (.inl 0)) L) t) block)
    (hshortbox : short ∈ Ico (2 ^ b) (2 ^ (b + 1)))
    (hr : (r : ℝ) ≤ N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2) /
      ((2 : ℝ) ^ a * N ^ (-DispersionExponents.tau)))
    (hshort : (short : ℝ) ≤ (2 : ℝ) ^ a * N ^ (-DispersionExponents.tau))
    (hq : N ^ (49 / 100 : ℝ) ≤ (r : ℝ) * short) :
    8 ≤ (2 : ℝ) ^ b ∧
      (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c ∧
      (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a ∧
      N ^ AffineDivisorMean.b5Tau / 16 ≤ (2 : ℝ) ^ a / (2 : ℝ) ^ b ∧
      (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) * (2 : ℝ) ^ (a + 1) ≤ N ^ (2 : ℕ) ∧
      A.primeSlopes (e (.inl 1)) ≤ 2 ^ a := by
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hinner := hb_typeII_inner_power_bounds_M26 A hD hN (e (.inl 0)) hNL hTN ht hσlo hσhi hj hj4 hbox hII hv hva
  have hgeom := hb_typeII_box_geometry_M26 A e hD hN hNL hTN ht hσlo hσhi hj hj4 hbox hII hv huc hva hproduct
  have hslo : (2 : ℝ) ^ b ≤ short := by exact_mod_cast (mem_Ico.mp hshortbox).1
  have hshi : (short : ℝ) ≤ 2 * 2 ^ b := by
    have hh := (mem_Ico.mp hshortbox).2.le
    rw [pow_succ, mul_comm] at hh
    exact_mod_cast hh
  have hsmall := typeII_short_box_geometry hN1 (pow_pos (by norm_num : (0 : ℝ) < 2) b)
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) a) hslo hshort
  have hlong := typeII_long_factor_bound hN1
    (by norm_num [DispersionExponents.sieveLevel, sieveDelta]) hinner.1 hr
  have hconst : (16 : ℝ) ≤ N ^ (1 / 1000 : ℝ) :=
    (by norm_num : (16 : ℝ) ≤ 40000000000000).trans (arithmetic_scales_M26 A hD hN).2.2
  have hlarge := typeII_short_box_large hN1 hconst (Nat.cast_nonneg r) hlong hshi hq
  exact ⟨hlarge, hgeom.1, hsmall.1, hsmall.2, hgeom.2.1, hgeom.2.2⟩

 theorem actualFamily_typeII_factorization_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R a : ℕ) [NeZero (FactorableUpper.codeModulus N)] (t : FactorableUpper.RosserFourierIndex N)
    (hVlo : N ^ (2 / 25 : ℝ) ≤ (2 : ℝ) ^ a) (hVhi : (2 : ℝ) ^ a ≤ N ^ (3 / 10 : ℝ)) :
    ∃ f g : ArithmeticFunction ℂ, actualFamilyWeight A e N hN L R t * actualRhoCoefficient A N = f * g ∧
      (∀ r, f r ≠ 0 → (r : ℝ) ≤ N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2) /
        ((2 : ℝ) ^ a * N ^ (-DispersionExponents.tau))) ∧
      (∀ short, g short ≠ 0 → (short : ℝ) ≤ (2 : ℝ) ^ a * N ^ (-DispersionExponents.tau)) ∧
      (∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) ∧
      (∀ short, ‖g short‖ ≤ (short.divisors.card : ℝ) ^ (10 ^ 18 + 6)) := by
  have hscales := typeII_factorization_scales (E := DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2) (one_lt_of_M26_quarter_le hN).le
    (by norm_num [DispersionExponents.sieveLevel, sieveDelta]) hVlo hVhi
  exact actualFamily_rho_wellFactorable_M26 A e N hN L R t _ _ hscales.1 hscales.2.1 hscales.2.2

theorem hb_typeII_cross_geometry_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {L T t block j a c u v : ℕ}
    (hNL : N ≤ L) (hTN : (T : ℝ) ≤ 10 * N) (ht : t ≤ A.primeForm (e (.inl 0)) T)
    {σ : ℝ} (hσlo : 7 / 24 ≤ σ) (hσhi : σ ≤ 301 / 1000) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    {box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ}
    (hbox : box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block j)
    (hII : ¬hbBoxTypeI σ block j box)
    (hv : hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v ≠ 0)
    (huc : u ∈ Ico (2 ^ c) (2 ^ (c + 1))) (hva : v ∈ Ico (2 ^ a) (2 ^ (a + 1)))
    (hproduct : u * v ∈ dyadicSlice (Ioc (A.primeForm (e (.inl 0)) L) t) block)
    (b : ℕ) (hSV : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a) :
    64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c := by
  have hinner := hb_typeII_inner_power_bounds_M26 A hD hN (e (.inl 0)) hNL hTN ht hσlo hσhi hj hj4 hbox hII hv hva
  have hconst : (512 : ℝ) ≤ N ^ (1 / 1000 : ℝ) :=
    (by norm_num : (512 : ℝ) ≤ 40000000000000).trans (arithmetic_scales_M26 A hD hN).2.2
  have hAj : (1 : ℝ) ≤ A.primeSlopes (e (.inl 1)) := by exact_mod_cast A.primeSlopes_pos (e (.inl 1))
  have hMhi : (u : ℝ) ≤ 2 * 2 ^ c := by
    have hh := (mem_Ico.mp huc).2.le
    rw [pow_succ, mul_comm] at hh
    exact_mod_cast hh
  have hVlo : (2 : ℝ) ^ a ≤ v := by exact_mod_cast (mem_Ico.mp hva).1
  have hv0 : (0 : ℝ) < v := (pow_pos (by norm_num : (0 : ℝ) < 2) a).trans_le hVlo
  have hint := mem_Ioc.mp (mem_filter.mp hproduct).1
  have hprodlo : N ≤ (u : ℝ) * v := hNL.trans (by
    have hh := (primeForm_gt_variable A (e (.inl 0)) L).le.trans hint.1.le
    exact_mod_cast hh)
  exact typeII_cross_box_geometry (one_lt_of_M26_quarter_le hN).le hconst hAj
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) a) hv0 hSV hVlo hinner.2 hMhi hprodlo

end

end Erdos287.PairPrimeMoment
