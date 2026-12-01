import Erdos287.Reduction

namespace Erdos287

/-- The finite set of denominators of a sequence. -/
def denominators {r : ℕ} (s : Fin r → ℕ) : Finset ℕ :=
  Finset.univ.image s

@[simp] theorem mem_denominators {r n : ℕ} {s : Fin r → ℕ} :
    n ∈ denominators s ↔ ∃ i, s i = n := by
  simp [denominators]

theorem sum_denominators {r : ℕ} {s : Fin r → ℕ} (hs : StrictMono s)
    {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ n ∈ denominators s, f n = ∑ i : Fin r, f (s i) := by
  exact Finset.sum_image (fun _ _ _ _ h => hs.injective h)

theorem sum_denominators_reciprocals_real {r : ℕ} {s : Fin r → ℕ}
    (hs : StrictMono s) :
    (∑ n ∈ denominators s, (n : ℝ)⁻¹) = ∑ i : Fin r, 1 / (s i : ℝ) := by
  simpa only [one_div] using sum_denominators hs (fun n => (n : ℝ)⁻¹)

theorem sum_denominators_reciprocals_rat {r : ℕ} {s : Fin r → ℕ}
    (hs : StrictMono s) :
    (∑ n ∈ denominators s, (n : ℚ)⁻¹) = ∑ i : Fin r, 1 / (s i : ℚ) := by
  simpa only [one_div] using sum_denominators hs (fun n => (n : ℚ)⁻¹)

theorem sum_denominators_reciprocals_eq_one {r : ℕ} {s : Fin r → ℕ}
    (hs : StrictMono s) (hsum : ∑ i : Fin r, 1 / (s i : ℝ) = 1) :
    ∑ n ∈ denominators s, (n : ℚ)⁻¹ = 1 := by
  rw [sum_denominators_reciprocals_rat hs]
  exact (sum_reciprocals_rat_iff_real s).mpr hsum

theorem denominators_bounds {r : ℕ} (hr : 0 < r) {s : Fin r → ℕ}
    (hs : StrictMono s) {n : ℕ} (hn : n ∈ denominators s) :
    s ⟨0, hr⟩ ≤ n ∧ n ≤ s ⟨r - 1, by omega⟩ := by
  obtain ⟨i, rfl⟩ := mem_denominators.mp hn
  exact ⟨hs.monotone (by change 0 ≤ i.val; omega),
    hs.monotone (by change i.val ≤ r - 1; omega)⟩

/-- A sequence crossing an integer has consecutive terms crossing that integer. -/
theorem exists_consecutive_crossing {r z : ℕ} (hr : 2 ≤ r) (s : Fin r → ℕ)
    (hfirst : s ⟨0, by omega⟩ ≤ z) (hlast : z < s ⟨r - 1, by omega⟩) :
    ∃ i : Fin (r - 1), s ⟨i.val, by omega⟩ ≤ z ∧
      z < s ⟨i.val + 1, by omega⟩ := by
  let A := Finset.univ.filter (fun i : Fin r => s i ≤ z)
  have hA : A.Nonempty := ⟨⟨0, by omega⟩, by simpa [A] using hfirst⟩
  obtain ⟨i, hi, himax⟩ := A.exists_max_image Fin.val hA
  have his : s i ≤ z := (Finset.mem_filter.mp hi).2
  have hi' : i.val < r - 1 := by
    have hne : i.val ≠ r - 1 := by
      intro heq
      have hieq : i = (⟨r - 1, by omega⟩ : Fin r) := Fin.ext heq
      rw [hieq] at his
      omega
    omega
  have hnext : z < s ⟨i.val + 1, by omega⟩ := by
    by_contra! h
    have hj : (⟨i.val + 1, by omega⟩ : Fin r) ∈ A := by simp [A, h]
    have := himax _ hj
    change i.val + 1 ≤ i.val at this
    omega
  exact ⟨⟨i.val, hi'⟩, his, hnext⟩

/-- Two consecutive omitted integers between the endpoints force a gap of at least three. -/
theorem three_le_max_gap_of_consecutive_omissions {r z : ℕ} (hr : 2 ≤ r)
    (s : Fin r → ℕ) (hfirst : s ⟨0, by omega⟩ ≤ z)
    (hlast : z + 1 ≤ s ⟨r - 1, by omega⟩)
    (hz : z ∉ denominators s) (hz1 : z + 1 ∉ denominators s) :
    3 ≤ max_gap r s := by
  obtain ⟨i, hi, hi1⟩ := exists_consecutive_crossing hr s hfirst (by omega)
  have hne : s ⟨i.val, by omega⟩ ≠ z := fun h => hz (mem_denominators.mpr ⟨_, h⟩)
  have hne1 : s ⟨i.val + 1, by omega⟩ ≠ z + 1 :=
    fun h => hz1 (mem_denominators.mpr ⟨_, h⟩)
  have hgap : 3 ≤ s ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩ := by omega
  exact hgap.trans (Finset.le_sup (f := fun i : Fin (r - 1) =>
    s ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩) (Finset.mem_univ i))

/-- The harmonic mass of an interval is bounded by its logarithmic integral. -/
theorem sum_reciprocals_Icc_le_log_div {m M : ℕ} (hm : 1 < m) (hmM : m ≤ M) :
    (∑ n ∈ Finset.Icc m M, (n : ℝ)⁻¹) ≤ Real.log ((M : ℝ) / (m - 1 : ℝ)) := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  calc
    (∑ n ∈ Finset.Icc m M, (n : ℝ)⁻¹) =
        ∑ n ∈ Finset.Ico m (M + 1), ((n + 1 : ℕ) - 1 : ℝ)⁻¹ := by
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
        Finset.Ico_add_one_right_eq_Icc]
    _ ≤ ∫ x in (m : ℝ)..(M + 1 : ℕ), (x - 1)⁻¹ :=
      AntitoneOn.sum_le_integral_Ico (by omega) (sub_inv_antitoneOn_Icc_right hm')
    _ = ∫ x in (m : ℝ) - 1..(M : ℝ), x⁻¹ := by
      rw [intervalIntegral.integral_comp_sub_right]
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    _ = Real.log ((M : ℝ) / (m - 1 : ℝ)) :=
      integral_inv_of_pos (by linarith) (by exact_mod_cast (show 0 < M by omega))

/-- A reciprocal sum of one in `[m,M]` forces `m ≤ M/e + 1`. -/
theorem lower_endpoint_le_div_exp_add_one {S : Finset ℕ} {m M : ℕ}
    (hm : 1 < m) (hmM : m ≤ M)
    (hS : ∀ n ∈ S, m ≤ n ∧ n ≤ M) (hsum : ∑ n ∈ S, (n : ℝ)⁻¹ = 1) :
    (m : ℝ) ≤ (M : ℝ) / Real.exp 1 + 1 := by
  have hsub : S ⊆ Finset.Icc m M := fun n hn => Finset.mem_Icc.mpr (hS n hn)
  have hlog : 1 ≤ Real.log ((M : ℝ) / (m - 1 : ℝ)) := by
    calc
      (1 : ℝ) = ∑ n ∈ S, (n : ℝ)⁻¹ := hsum.symm
      _ ≤ ∑ n ∈ Finset.Icc m M, (n : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ _ := sum_reciprocals_Icc_le_log_div hm hmM
  have hm' : (0 : ℝ) < m - 1 := by
    have : (1 : ℝ) < m := by exact_mod_cast hm
    linarith
  have hM' : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have he := (Real.le_log_iff_exp_le (div_pos hM' hm')).mp hlog
  have hmul : Real.exp 1 * (m - 1 : ℝ) ≤ M := (le_div_iff₀ hm').mp he
  have hdiv : (m - 1 : ℝ) ≤ (M : ℝ) / Real.exp 1 :=
    (le_div_iff₀ (Real.exp_pos 1)).mpr (by simpa only [mul_comm] using hmul)
  linarith

theorem first_denominator_le_div_exp_add_one {r : ℕ} (hr : 2 ≤ r)
    {s : Fin r → ℕ} (hs : StrictMono s) (hfirst : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin r, 1 / (s i : ℝ) = 1) :
    (s ⟨0, by omega⟩ : ℝ) ≤ (s ⟨r - 1, by omega⟩ : ℝ) / Real.exp 1 + 1 := by
  apply lower_endpoint_le_div_exp_add_one hfirst
    (hs.monotone (show (⟨0, by omega⟩ : Fin r) ≤ ⟨r - 1, by omega⟩ from by
      change 0 ≤ r - 1
      omega))
  · exact fun n hn => denominators_bounds (by omega) hs hn
  · rw [sum_denominators_reciprocals_real hs]
    exact hsum

end Erdos287
