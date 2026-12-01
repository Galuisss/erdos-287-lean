import Erdos287.RootDistributionReduction.TypeIISharedShort.Smoothing.HBSupport

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem typeIISharedHBShortUpper_quarter {s : Finset ℕ} {block j : ℕ} {σ : ℝ}
    (hσ : 7 / 24 ≤ σ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ activeFactorBoxes s block j) (hI : ¬hbBoxTypeI σ block j box) :
    (typeIISharedHBShortUpper (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) : ℝ) ≤
      131072 * (FactorableUpper.dyadicUpper block : ℝ) ^ (1 / 4 : ℝ) := by
  classical
  let x : ℝ := FactorableUpper.dyadicUpper block
  have hx : 1 < x := by
    have hp := Nat.one_le_two_pow (n := block)
    have hn : 1 < FactorableUpper.dyadicUpper block := by
      unfold FactorableUpper.dyadicUpper
      rw [pow_succ]
      omega
    dsimp only [x]
    exact_mod_cast hn
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog := (Real.log_pos hx).ne'
  obtain ⟨m, hm, hactive⟩ := (mem_filter.mp hbox).2
  have hspec := hbBoxSelection_spec hσ hj box hm hactive
  have hnot : ¬∃ i, hbBoxSelection σ block j box = {i} ∧ j ≤ i.val ∧
      σ ≤ boxFactorExponent x box i := by
    rintro ⟨i, hi, hij, hwi⟩
    exact hI ⟨i, hij, hwi⟩
  have hν := (hspec.resolve_left hnot).2
  have hinner : (hbBoxOuterSelection σ block j box)ᶜ = hbBoxSelection σ block j box := by
    simp only [hbBoxOuterSelection, ite_eq_right hI, compl_compl]
  have hcard : (hbBoxSelection σ block j box).card ≤ 8 := by
    apply (card_le_univ _).trans
    rw [Fintype.card_fin, HeathBrown.factors_length _ hj]
    omega
  have htwo : (2 : ℝ) ^ (hbBoxSelection σ block j box).card ≤ 256 := by
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hcard).trans_eq (by norm_num)
  have he : x ^ (9 * HeathBrown.dyadicError x) = 512 := by
    calc
      _ = Real.exp ((9 : ℝ) * Real.log 2) := by
        rw [Real.rpow_def_of_pos hx0, HeathBrown.dyadicError]
        congr 1
        field_simp [hlog]
        <;> ring
      _ = (Real.exp (Real.log 2)) ^ (9 : ℕ) := Real.exp_nat_mul _ _
      _ = _ := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have herror : x ^ boxGroupingError x (HeathBrown.factors (dyadicHBCutoff block) j).length ≤ 512 :=
    (Real.rpow_le_rpow_of_exponent_le hx.le (hbBoxGroupingError_le_nine hx hj hj4 _)).trans_eq he
  calc
    _ = x ^ (∑ i ∈ hbBoxSelection σ block j box, boxFactorExponent x box i) *
        (2 : ℝ) ^ (hbBoxSelection σ block j box).card := by
      unfold typeIISharedHBShortUpper
      rw [hinner, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← boxSelectedLower_eq_rpow hx]
    _ ≤ x ^ (1 / 4 + boxGroupingError x (HeathBrown.factors (dyadicHBCutoff block) j).length) * 256 :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx.le hν) htwo (by positivity) (by positivity)
    _ = 256 * x ^ (1 / 4 : ℝ) *
        x ^ boxGroupingError x (HeathBrown.factors (dyadicHBCutoff block) j).length := by
      rw [Real.rpow_add hx0]
      ring
    _ ≤ 256 * x ^ (1 / 4 : ℝ) * 512 := mul_le_mul_of_nonneg_left herror (by positivity)
    _ = _ := by ring

attribute [local irreducible] sieveDimension M26

theorem typeIISharedHBShortUpper_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {s : Finset ℕ} {block j : ℕ} {σ : ℝ}
    (hσ : 7 / 24 ≤ σ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ activeFactorBoxes s block j) (hI : ¬hbBoxTypeI σ block j box)
    (hxN : (FactorableUpper.dyadicUpper block : ℝ) ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18)) :
    (typeIISharedHBShortUpper (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) : ℝ) ≤
      N ^ (1 / 2 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hc : (131072 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    have hh := AffineDivisorMean.log_ge_one_e24_of_quarter hN
    linarith only [hh]
  calc
    _ ≤ 131072 * (FactorableUpper.dyadicUpper block : ℝ) ^ (1 / 4 : ℝ) :=
      typeIISharedHBShortUpper_quarter hσ hj hj4 box hbox hI
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * (N ^ (1 + 2 / (10 : ℝ) ^ 18)) ^ (1 / 4 : ℝ) :=
      mul_le_mul hc (Real.rpow_le_rpow (Nat.cast_nonneg _) hxN (by norm_num)) (by positivity) (by positivity)
    _ = N ^ (1 / (10 : ℝ) ^ 18 + (1 + 2 / (10 : ℝ) ^ 18) * (1 / 4 : ℝ)) := by
      rw [← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

theorem typeIISharedHBShortUpper_source_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {X Y block j : ℕ} {σ : ℝ} (hY : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hσ : 7 / 24 ≤ σ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ activeFactorBoxes (Ioc X Y) block j) (hI : ¬hbBoxTypeI σ block j box) :
    (typeIISharedHBShortUpper (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) : ℝ) ≤
      N ^ (1 / 2 : ℝ) := by
  obtain ⟨m, hm, hactive⟩ := (mem_filter.mp hbox).2
  have hw := (mem_hbWindow_iff X Y block m).mp hm
  have hmY := (mem_Ioc.mp (mem_filter.mp hm).1).2
  have hmL : 2 ^ block ≤ m := by
    have hh := (le_max_right X (2 ^ block - 1)).trans_lt hw.1
    have hp := Nat.two_pow_pos block
    omega
  have hxY : FactorableUpper.dyadicUpper block ≤ 2 * Y := by
    change 2 ^ (block + 1) ≤ 2 * Y
    rw [pow_succ]
    omega
  have h2 : (2 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [one_le_log_of_M26_quarter_le hN]
  apply typeIISharedHBShortUpper_M26 hN hσ hj hj4 box hbox hI
  calc
    _ ≤ 2 * (Y : ℝ) := by exact_mod_cast hxY
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
      mul_le_mul h2 hY (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add (pos_of_M26_quarter_le hN)]; congr 1; ring

end
end Erdos287.PairPrimeMoment
