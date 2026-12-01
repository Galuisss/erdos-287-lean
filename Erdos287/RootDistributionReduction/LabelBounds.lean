import Erdos287.RootDistributionReduction.BVRange
import Erdos287.DivisorPointwise.Powers

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

abbrev DivisorLabel (k : ℕ) := ((Fin k → ℕ) × (Fin k → ℕ)) × ℕ

theorem card_divisor_label_fiber {k : ℕ} (T : Finset (DivisorLabel k)) (m : DivisorLabel k → ℕ)
    (hdiv : ∀ x ∈ T, (∀ i, x.1.1 i ∣ m x) ∧ (∀ i, x.1.2 i ∣ m x) ∧ x.2 ∣ m x)
    {r : ℕ} (hr : 0 < r) :
    (T.filter (fun x ↦ m x = r)).card ≤ r.divisors.card ^ (2 * k + 1) := by
  classical
  let F := T.filter (fun x ↦ m x = r)
  let encode : F → ((Fin k → r.divisors) × (Fin k → r.divisors)) × r.divisors := fun x ↦
    ⟨⟨fun i ↦ ⟨x.val.1.1 i, Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp x.property).2 ▸ (hdiv x.val (Finset.mem_filter.mp x.property).1).1 i, hr.ne'⟩⟩,
      fun i ↦ ⟨x.val.1.2 i, Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp x.property).2 ▸ (hdiv x.val (Finset.mem_filter.mp x.property).1).2.1 i, hr.ne'⟩⟩⟩,
      ⟨x.val.2, Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp x.property).2 ▸ (hdiv x.val (Finset.mem_filter.mp x.property).1).2.2, hr.ne'⟩⟩⟩
  have hinj : Function.Injective encode := by
    intro x y hxy
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext
      · funext i
        exact congrArg Subtype.val (congrFun (congrArg (fun z ↦ z.1.1) hxy) i)
      · funext i
        exact congrArg Subtype.val (congrFun (congrArg (fun z ↦ z.1.2) hxy) i)
    · exact congrArg (fun z ↦ z.2.val) hxy
  have hc := Fintype.card_le_of_injective encode hinj
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hc
  convert hc using 1
  rw [show 2 * k + 1 = k + k + 1 by omega, pow_add, pow_add]
  simp only [pow_one]

theorem divisor_label_fiber_weight {k : ℕ} (T : Finset (DivisorLabel k)) (m : DivisorLabel k → ℕ)
    (c : DivisorLabel k → ℝ)
    (hdiv : ∀ x ∈ T, (∀ i, x.1.1 i ∣ m x) ∧ (∀ i, x.1.2 i ∣ m x) ∧ x.2 ∣ m x)
    (hc : ∀ x ∈ T, |c x| ≤ (x.2.divisors.card : ℝ) ^ 3) {r : ℕ} (hr : 0 < r) :
    (∑ x ∈ T.filter (fun x ↦ m x = r), |c x|) ≤ (r.divisors.card : ℝ) ^ (2 * k + 4) := by
  classical
  have ht : ∀ x ∈ T.filter (fun x ↦ m x = r), |c x| ≤ (r.divisors.card : ℝ) ^ 3 := by
    intro x hx
    obtain ⟨hxT, hxr⟩ := Finset.mem_filter.mp hx
    have hqd : x.2 ∣ r := hxr ▸ (hdiv x hxT).2.2
    have hτ : (x.2.divisors.card : ℝ) ≤ r.divisors.card := by
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hr.ne' hqd)
    exact (hc x hxT).trans (pow_le_pow_left₀ (by positivity) hτ 3)
  calc
    _ ≤ ∑ x ∈ T.filter (fun x ↦ m x = r), (r.divisors.card : ℝ) ^ 3 := Finset.sum_le_sum ht
    _ = ((T.filter (fun x ↦ m x = r)).card : ℝ) * (r.divisors.card : ℝ) ^ 3 := by simp
    _ ≤ (r.divisors.card : ℝ) ^ (2 * k + 1) * (r.divisors.card : ℝ) ^ 3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_divisor_label_fiber T m hdiv hr
    _ = _ := by rw [← pow_add]

private theorem label_divisor_exponent_budget (k : ℕ) (hk : 1000 ≤ k) :
    4 * (2 * k + 4) * 10 ^ 18 ≤ k ^ 8 := by
  have hs : 12 * 10 ^ 18 ≤ k ^ 7 :=
    (by norm_num : 12 * 10 ^ 18 ≤ (1000 : ℕ) ^ 7).trans (Nat.pow_le_pow_left hk 7)
  calc
    _ ≤ k * (12 * 10 ^ 18) := by nlinarith
    _ ≤ k * k ^ 7 := Nat.mul_le_mul_left k hs
    _ = _ := by ring

attribute [local irreducible] sieveDimension M26

theorem divisor_label_fiber_tiny_M26 (T : Finset (DivisorLabel sieveDimension)) (m : DivisorLabel sieveDimension → ℕ)
    (c : DivisorLabel sieveDimension → ℝ)
    (hdiv : ∀ x ∈ T, (∀ i, x.1.1 i ∣ m x) ∧ (∀ i, x.1.2 i ∣ m x) ∧ x.2 ∣ m x)
    (hc : ∀ x ∈ T, |c x| ≤ (x.2.divisors.card : ℝ) ^ 3)
    {X : ℝ} (hX : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ X) {r : ℕ} (hr : 0 < r) (hrX : (r : ℝ) ≤ X ^ 3) :
    (∑ x ∈ T.filter (fun x ↦ m x = r), |c x|) ≤ X ^ (1 / (10 : ℝ) ^ 18) :=
  (divisor_label_fiber_weight T m c hdiv hc hr).trans
    (divisor_pow_le_tiny_rpow_of_budget_M26 hX hr hrX
      (label_divisor_exponent_budget sieveDimension (Nat.le_trans (by norm_num : 1000 ≤ 1000000) sieveDimension_ge_million)))

end

end Erdos287.PairPrimeMoment
