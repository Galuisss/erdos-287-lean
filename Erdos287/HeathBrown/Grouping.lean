import Erdos287.HeathBrown.Factors
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Finite factor grouping for the Type I/II alternative in the order-four decomposition. -/

noncomputable section

open Finset
open scoped BigOperators

namespace Erdos287.HeathBrown

/-- A finite sum with summands below `b` crosses `a` before reaching `a+b`. -/
lemma exists_subset_sum_interval {ι : Type*} (s : Finset ι) (w : ι → ℝ) {a b : ℝ}
    (ha : 0 < a) (hw : ∀ i ∈ s, w i < b) (hs : a ≤ ∑ i ∈ s, w i) :
    ∃ t ⊆ s, a ≤ ∑ i ∈ t, w i ∧ (∑ i ∈ t, w i) < a + b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty] at hs; linarith
  | @insert i s hi ih =>
      by_cases htail : a ≤ ∑ j ∈ s, w j
      · obtain ⟨t, hts, htl, htu⟩ := ih (fun j hj => hw j (Finset.mem_insert_of_mem hj)) htail
        exact ⟨t, hts.trans (Finset.subset_insert i s), htl, htu⟩
      · refine ⟨insert i s, Finset.Subset.refl _, hs, ?_⟩
        rw [Finset.sum_insert hi]
        have hwi := hw i (Finset.mem_insert_self i s)
        linarith

/-- Four weights exceeding `1/4` would already have sum above one. -/
lemma card_large_le_three {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : (∑ i ∈ s, w i) ≤ 1) :
    (s.filter fun i => (1 / 4 : ℝ) < w i).card ≤ 3 := by
  classical
  let large := s.filter fun i => (1 / 4 : ℝ) < w i
  change large.card ≤ 3
  by_contra hcard
  have hc : 4 ≤ large.card := by omega
  have hne : large.Nonempty := Finset.card_pos.mp (by omega)
  have hlt : (large.card : ℝ) * (1 / 4) < ∑ i ∈ large, w i := by
    calc
      _ = ∑ _i ∈ large, (1 / 4 : ℝ) := by simp
      _ < _ := Finset.sum_lt_sum_of_nonempty hne
        (fun i hi => (Finset.mem_filter.mp hi).2)
  have hle : (∑ i ∈ large, w i) ≤ 1 := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i hi _ => hw i hi)).trans hs
  have hcR : (4 : ℝ) ≤ large.card := by exact_mod_cast hc
  linarith

/-- The small factors contain a product with exponent in `[1-3σ,1/4]`. -/
theorem exists_typeII_subset {ι : Type*} (s : Finset ι) (w : ι → ℝ) {σ : ℝ}
    (hσlo : 7 / 24 < σ) (hσhi : σ < 1 / 3)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hsmall : ∀ i ∈ s, w i < σ) :
    ∃ t ⊆ s, 1 - 3 * σ ≤ ∑ i ∈ t, w i ∧ (∑ i ∈ t, w i) ≤ 1 / 4 := by
  classical
  let small := s.filter fun i => w i ≤ (1 / 4 : ℝ)
  let large := s.filter fun i => (1 / 4 : ℝ) < w i
  have hσpos : 0 ≤ σ := by linarith
  have hcard : large.card ≤ 3 := card_large_le_three s w hw hs.le
  have hlarge : (∑ i ∈ large, w i) ≤ 3 * σ := by
    calc
      _ ≤ ∑ _i ∈ large, σ := Finset.sum_le_sum fun i hi =>
        (hsmall i (Finset.mem_filter.mp hi).1).le
      _ = (large.card : ℝ) * σ := by simp
      _ ≤ 3 * σ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hσpos
  have hsplit : (∑ i ∈ small, w i) + (∑ i ∈ large, w i) = 1 := by
    calc
      _ = ∑ i ∈ s, w i := by
        simpa only [small, large, not_le] using
          Finset.sum_filter_add_sum_filter_not s (fun i => w i ≤ (1 / 4 : ℝ)) w
      _ = 1 := hs
  have hsum : 1 - 3 * σ ≤ ∑ i ∈ small, w i := by linarith
  by_cases hone : ∃ i ∈ small, 1 - 3 * σ ≤ w i
  · obtain ⟨i, hi, hwi⟩ := hone
    refine ⟨{i}, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hi).1, ?_, ?_⟩
    · simpa using hwi
    · simpa using (Finset.mem_filter.mp hi).2
  · have hlt : ∀ i ∈ small, w i < 1 - 3 * σ := by
      intro i hi
      by_contra h
      exact hone ⟨i, hi, le_of_not_gt h⟩
    obtain ⟨t, hts, htl, htu⟩ := exists_subset_sum_interval small w
      (by linarith : 0 < 1 - 3 * σ) hlt hsum
    exact ⟨t, hts.trans (Finset.filter_subset _ _), htl, by linarith⟩

/-- A long free factor gives Type I; the remaining case gives a Type II partial product. -/
theorem typeI_or_typeII {ι : Type*} (s μ : Finset ι) (w : ι → ℝ) {σ : ℝ}
    (hσlo : 7 / 24 < σ) (hσhi : σ < 1 / 3)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hμ : ∀ i ∈ s, i ∈ μ → w i ≤ 1 / 4) :
    (∃ i ∈ s, i ∉ μ ∧ σ ≤ w i) ∨
      ∃ t ⊆ s, 1 - 3 * σ ≤ ∑ i ∈ t, w i ∧ (∑ i ∈ t, w i) ≤ 1 / 4 := by
  classical
  by_cases hlong : ∃ i ∈ s, i ∉ μ ∧ σ ≤ w i
  · exact Or.inl hlong
  · apply Or.inr
    apply exists_typeII_subset s w hσlo hσhi hw hs
    intro i hi
    by_cases him : i ∈ μ
    · have := hμ i hi him
      linarith
    · by_contra h
      exact hlong ⟨i, hi, him, le_of_not_gt h⟩

/-- The partial-product interval with a total exponent loss and enlarged Möbius cutoff. -/
theorem exists_typeII_subset_perturbed {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    {σ ε : ℝ} (hσ : 7 / 24 ≤ σ) (hε : 0 ≤ ε)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hslo : 1 - ε ≤ ∑ i ∈ s, w i) (hshi : (∑ i ∈ s, w i) ≤ 1)
    (hlarge : ∀ i ∈ s, 1 / 4 + ε < w i → w i < σ) :
    ∃ t ⊆ s, 1 - 3 * σ - ε ≤ ∑ i ∈ t, w i ∧
      (∑ i ∈ t, w i) ≤ 1 / 4 + ε := by
  classical
  by_cases ha : 1 - 3 * σ - ε ≤ 0
  · exact ⟨∅, Finset.empty_subset s, by simpa using ha, by simpa using (by linarith : (0 : ℝ) ≤ 1 / 4 + ε)⟩
  let small := s.filter fun i => w i ≤ 1 / 4 + ε
  let large := s.filter fun i => 1 / 4 + ε < w i
  have hcard : large.card ≤ 3 := by
    apply (Finset.card_le_card (show large ⊆ s.filter (fun i => (1 / 4 : ℝ) < w i) from ?_)).trans
      (card_large_le_three s w hw hshi)
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨his, hiw⟩
    exact Finset.mem_filter.mpr ⟨his, by linarith⟩
  have hlarge_sum : (∑ i ∈ large, w i) ≤ 3 * σ := by
    calc
      _ ≤ ∑ _i ∈ large, σ := Finset.sum_le_sum fun i hi =>
        (hlarge i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2).le
      _ = (large.card : ℝ) * σ := by simp
      _ ≤ 3 * σ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by linarith)
  have hsplit : (∑ i ∈ small, w i) + (∑ i ∈ large, w i) = ∑ i ∈ s, w i := by
    simpa only [small, large, not_le] using
      Finset.sum_filter_add_sum_filter_not s (fun i => w i ≤ 1 / 4 + ε) w
  have hsum : 1 - 3 * σ - ε ≤ ∑ i ∈ small, w i := by linarith
  by_cases hone : ∃ i ∈ small, 1 - 3 * σ - ε ≤ w i
  · obtain ⟨i, hi, hwi⟩ := hone
    exact ⟨{i}, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hi).1,
      by simpa using hwi, by simpa using (Finset.mem_filter.mp hi).2⟩
  · have hlt : ∀ i ∈ small, w i < 1 - 3 * σ - ε := by
      intro i hi
      by_contra h
      exact hone ⟨i, hi, le_of_not_gt h⟩
    obtain ⟨t, hts, htl, htu⟩ := exists_subset_sum_interval small w
      (lt_of_not_ge ha) hlt hsum
    exact ⟨t, hts.trans (Finset.filter_subset _ _), htl, by linarith⟩

/-- The perturbed Type I/II alternative with an explicit finite set of Möbius indices. -/
theorem typeI_or_typeII_perturbed {ι : Type*} (s μ : Finset ι) (w : ι → ℝ)
    {σ ε : ℝ} (hσ : 7 / 24 ≤ σ) (hε : 0 ≤ ε)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hslo : 1 - ε ≤ ∑ i ∈ s, w i) (hshi : (∑ i ∈ s, w i) ≤ 1)
    (hμ : ∀ i ∈ s, i ∈ μ → w i ≤ 1 / 4 + ε) :
    (∃ i ∈ s, i ∉ μ ∧ σ ≤ w i) ∨
      ∃ t ⊆ s, 1 - 3 * σ - ε ≤ ∑ i ∈ t, w i ∧
        (∑ i ∈ t, w i) ≤ 1 / 4 + ε := by
  classical
  by_cases hlong : ∃ i ∈ s, i ∉ μ ∧ σ ≤ w i
  · exact Or.inl hlong
  · apply Or.inr
    apply exists_typeII_subset_perturbed s w hσ hε hw hslo hshi
    intro i hi hlarge
    by_cases him : i ∈ μ
    · have := hμ i hi him
      linarith
    · by_contra h
      exact hlong ⟨i, hi, him, le_of_not_gt h⟩

lemma moebiusTrunc_ne_zero_le {U d : ℕ} (hd : moebiusTrunc U d ≠ 0) : d ≤ U := by
  by_contra h
  exact hd (by simp [h])

/-- Every nonzero Heath–Brown summand has its first `j` integer factors at most `U`. -/
lemma moebius_factors_le {U j n : ℕ} {ds : List ℕ} (hj : 1 ≤ j)
    (hds : ds ∈ factorizations (2 * j) n)
    (hterm : (List.zipWith (fun f d => f d) (factors U j) ds).prod ≠ 0)
    {i : ℕ} (hi : i < j) : ds[i]'(by rw [factorizations_length hds]; omega) ≤ U := by
  have hif : i < (factors U j).length := by rw [factors_length U hj]; omega
  have hid : i < ds.length := by rw [factorizations_length hds]; omega
  have hiz : i < (List.zipWith (fun f d => f d) (factors U j) ds).length := by
    simpa only [List.length_zipWith, lt_min_iff] using And.intro hif hid
  have hne : (List.zipWith (fun f d => f d) (factors U j) ds)[i] ≠ 0 := by
    intro heq
    exact hterm (List.prod_eq_zero (heq ▸ List.getElem_mem hiz))
  have hfi : (factors U j)[i] = moebiusTrunc U := by
    simp [factors, hi]
  apply moebiusTrunc_ne_zero_le
  simpa only [List.getElem_zipWith, hfi] using hne

/-- The actual logarithmic exponent of an integer factor at scale `x`. -/
def factorExponent (x : ℝ) (ds : List ℕ) (i : Fin ds.length) : ℝ :=
  Real.log (ds.get i) / Real.log x

lemma factorExponent_sum {k n : ℕ} {ds : List ℕ}
    (hds : ds ∈ factorizations k n) (x : ℝ) :
    (∑ i : Fin ds.length, factorExponent x ds i) = Real.log n / Real.log x := by
  have hprod : (∏ i : Fin ds.length, ds.get i) = n := by
    rw [← List.prod_ofFn, List.ofFn_get]
    exact factorizations_prod hds
  unfold factorExponent
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  congr 1
  rw [← Real.log_prod (fun i _ => by
    exact_mod_cast (factorizations_pos hds (ds.get i) (List.get_mem ds i)).ne')]
  rw [← Nat.cast_prod, hprod]

/-- A subset sum of factor exponents is the logarithmic exponent of its integer product. -/
lemma factorExponent_partial_sum {k n : ℕ} {ds : List ℕ}
    (hds : ds ∈ factorizations k n) (x : ℝ) (t : Finset (Fin ds.length)) :
    (∑ i ∈ t, factorExponent x ds i) =
      Real.log (∏ i ∈ t, ds.get i) / Real.log x := by
  unfold factorExponent
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  congr 1
  rw [← Real.log_prod (fun i _ => by
    exact_mod_cast (factorizations_pos hds (ds.get i) (List.get_mem ds i)).ne')]

/-- Group an actual nonzero Heath–Brown summand using its logarithmic factor lengths. -/
theorem factorization_typeI_or_typeII_perturbed {U j n : ℕ} {ds : List ℕ}
    (hj : 1 ≤ j) (hds : ds ∈ factorizations (2 * j) n)
    (hterm : (List.zipWith (fun f d => f d) (factors U j) ds).prod ≠ 0)
    {x σ ε : ℝ} (hx : 1 < x) (hσ : 7 / 24 ≤ σ) (hε : 0 ≤ ε)
    (hnlo : 1 - ε ≤ Real.log n / Real.log x) (hnhi : Real.log n / Real.log x ≤ 1)
    (hU : Real.log U / Real.log x ≤ 1 / 4 + ε) :
    (∃ i : Fin ds.length, j ≤ i.val ∧ σ ≤ factorExponent x ds i) ∨
      ∃ t : Finset (Fin ds.length),
        1 - 3 * σ - ε ≤ ∑ i ∈ t, factorExponent x ds i ∧
          (∑ i ∈ t, factorExponent x ds i) ≤ 1 / 4 + ε := by
  classical
  have hxlog : 0 < Real.log x := Real.log_pos hx
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin ds.length)), 0 ≤ factorExponent x ds i := by
    intro i _
    exact div_nonneg (Real.log_natCast_nonneg _) hxlog.le
  have hμ : ∀ i ∈ (Finset.univ : Finset (Fin ds.length)),
      i ∈ (Finset.univ.filter fun i : Fin ds.length => i.val < j) →
        factorExponent x ds i ≤ 1 / 4 + ε := by
    intro i _ hi
    have hdi : ds.get i ≤ U := moebius_factors_le hj hds hterm (Finset.mem_filter.mp hi).2
    have hdpos : (0 : ℝ) < ds.get i := by
      exact_mod_cast factorizations_pos hds (ds.get i) (List.get_mem ds i)
    exact (div_le_div_of_nonneg_right
      (Real.log_le_log hdpos (by exact_mod_cast hdi)) hxlog.le).trans hU
  have h := typeI_or_typeII_perturbed Finset.univ
    (Finset.univ.filter fun i : Fin ds.length => i.val < j) (factorExponent x ds)
    hσ hε hw (by simpa only [factorExponent_sum hds] using hnlo)
    (by simpa only [factorExponent_sum hds] using hnhi) hμ
  simpa only [Finset.mem_univ, Finset.mem_filter, true_and, not_lt, exists_prop,
    Finset.subset_univ, true_and] using h

/-- The logarithmic width of a dyadic interval. -/
def dyadicError (x : ℝ) : ℝ := Real.log 2 / Real.log x

/-- The natural fourth-root cutoff covers every integer up to the real scale `x`. -/
lemma ceil_cutoff_covers {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : (n : ℝ) ≤ x) :
    n ≤ ⌈x ^ (1 / 4 : ℝ)⌉₊ ^ 4 := by
  have hroot : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hx (1 / 4 : ℝ))
    (Nat.le_ceil (x ^ (1 / 4 : ℝ))) 4
  have hbound : x ≤ (⌈x ^ (1 / 4 : ℝ)⌉₊ : ℝ) ^ 4 := by simpa only [hroot] using hpow
  exact_mod_cast hn.trans hbound

/-- A single numerical logarithm threshold makes the dyadic perturbation at most `10⁻¹⁸`. -/
lemma dyadicError_le {x : ℝ} (hx : (2 : ℝ) ^ 60 ≤ Real.log x) :
    dyadicError x ≤ 1 / (10 : ℝ) ^ 18 := by
  have hlarge : (10 : ℝ) ^ 18 ≤ Real.log x :=
    (by norm_num : (10 : ℝ) ^ 18 ≤ (2 : ℝ) ^ 60).trans hx
  have hxlog : 0 < Real.log x := by linarith
  have hlogtwo : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  unfold dyadicError
  apply (div_le_iff₀ hxlog).mpr
  linarith

lemma ceil_cutoff_log_bound {x : ℝ} (hx : 1 < x) :
    Real.log (⌈x ^ (1 / 4 : ℝ)⌉₊ : ℕ) / Real.log x ≤ 1 / 4 + dyadicError x := by
  have hxpos : 0 < x := by linarith
  have hrpos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hrone : 1 ≤ x ^ (1 / 4 : ℝ) := Real.one_le_rpow hx.le (by norm_num)
  have hceilpos : (0 : ℝ) < (⌈x ^ (1 / 4 : ℝ)⌉₊ : ℕ) := hrpos.trans_le (Nat.le_ceil _)
  have hceil : (⌈x ^ (1 / 4 : ℝ)⌉₊ : ℝ) ≤ 2 * x ^ (1 / 4 : ℝ) := by
    have := Nat.ceil_lt_add_one hrpos.le
    linarith
  have hlog := Real.log_le_log hceilpos hceil
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hrpos.ne', Real.log_rpow hxpos] at hlog
  apply (div_le_iff₀ (Real.log_pos hx)).mpr
  unfold dyadicError
  rw [add_mul, div_mul_cancel₀ _ (Real.log_pos hx).ne']
  linarith

/-- Actual factors on `[x/2,x]` with the cutoff `ceil(x^(1/4))` satisfy the perturbed grouping. -/
theorem dyadic_factorization_typeI_or_typeII {x σ : ℝ} (hx : 1 < x) (hσ : 7 / 24 ≤ σ)
    {j n : ℕ} {ds : List ℕ} (hj : 1 ≤ j)
    (hds : ds ∈ factorizations (2 * j) n)
    (hterm : (List.zipWith (fun f d => f d) (factors ⌈x ^ (1 / 4 : ℝ)⌉₊ j) ds).prod ≠ 0)
    (hnlo : x / 2 ≤ n) (hnhi : (n : ℝ) ≤ x) :
    (∃ i : Fin ds.length, j ≤ i.val ∧ σ ≤ factorExponent x ds i) ∨
      ∃ t : Finset (Fin ds.length),
        1 - 3 * σ - dyadicError x ≤ ∑ i ∈ t, factorExponent x ds i ∧
          (∑ i ∈ t, factorExponent x ds i) ≤ 1 / 4 + dyadicError x := by
  have hxpos : 0 < x := by linarith
  have hxlog : 0 < Real.log x := Real.log_pos hx
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by linarith : (0 : ℝ) < x / 2) hnlo
  apply factorization_typeI_or_typeII_perturbed hj hds hterm hx hσ
    (div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hxlog.le)
    ?_ ?_ (ceil_cutoff_log_bound hx)
  · have hlog := Real.log_le_log (by linarith : (0 : ℝ) < x / 2) hnlo
    rw [Real.log_div hxpos.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hlog
    apply (le_div_iff₀ hxlog).mpr
    change (1 - Real.log 2 / Real.log x) * Real.log x ≤ Real.log n
    rw [sub_mul, div_mul_cancel₀ _ hxlog.ne', one_mul]
    exact hlog
  · apply (div_le_iff₀ hxlog).mpr
    simpa using Real.log_le_log hnpos hnhi

end Erdos287.HeathBrown
