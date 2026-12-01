import Erdos287.AffineDivisorMean.DispersionColumns
import Erdos287.AffineDivisorMean.AbsoluteWeight
import Erdos287.AffineDivisorMean.AbsoluteTwoColumns

/-! The explicit B5 polynomial budget on the actual two-column congruence domain. -/

namespace Erdos287.AffineDivisorMean

open scoped Classical

theorem dispersionColumn_absWeight_at_quotient {ι : Type*} (J : Finset ι) (A : ι → ℕ) (B : ι → ℤ)
    (N Y u s n : ℕ) [NeZero s] (a : ℤ) (hu : u.Coprime s)
    (hn : n ∈ dispersionProgression N Y u s a) :
    (dispersionColumn A B N Y u s a).absWeight (dispersionFactorSet J) (n / s) =
      dispersionAbsColumnWeight J A B u s a n := by
  unfold AffineColumn.absWeight
  calc
    _ = ∏ j ∈ dispersionFactorSet J, ((dispersionValue A B u s a n j).natAbs.divisors.card : ℝ) := by
      apply Finset.prod_congr rfl
      intro j _hj
      rw [dispersionColumn_value A B N Y u s n a hu hn j]
    _ = _ := by
      rw [dispersionFactorSet, Finset.prod_disjSum]
      norm_num [Fin.prod_univ_two, dispersionValue, dispersionAbsColumnWeight]

theorem dispersion_divisor_abs_mean {ι : Type*} (J : Finset ι) (A : ι → ℕ) (B : ι → ℤ)
    (N Y : Bool → ℕ) (M L U D m H : ℕ) (a : ℤ)
    {X α V : ℝ} (hX : 2 ≤ X) (hα : 0 < α) (hα' : α ≤ 1) (hm : 4 / α < (m : ℝ))
    (hL : 0 < L) (hV : 0 ≤ V) (hM : (M : ℝ) ≤ X) (hU : (U : ℝ) ≤ X)
    (hD : 1 ≤ D) (hA : ∀ j ∈ J, 0 < A j ∧ A j ≤ D)
    (hNs : ∀ b s, s ∈ Finset.Icc L U → s ≤ N b + 1)
    (hdensity : ∀ b s, s ∈ Finset.Icc L U → X ^ α ≤ ((N b + Y b) / s : ℕ))
    (hright : ∀ b, ((N b + Y b : ℕ) : ℝ) ≤ 8 * V)
    (hnonzero : ∀ b u s, u ∈ Finset.Icc 1 M → s ∈ (Finset.Icc L U).filter (fun s => IsUnit (a : ZMod s)) →
      ∀ n ∈ dispersionProgression (N b) (Y b) u s a,
        ∀ j ∈ dispersionFactorSet J, dispersionValue A B u s a n j ≠ 0)
    (hupper : ∀ b u s, u ∈ Finset.Icc 1 M → s ∈ (Finset.Icc L U).filter (fun s => IsUnit (a : ZMod s)) →
      ∀ n ∈ dispersionProgression (N b) (Y b) u s a,
        ∀ j ∈ dispersionFactorSet J, ((dispersionValue A B u s a n j).natAbs : ℝ) ≤ X) :
    let j := 2 + J.card
    let t := (m * (H * j) + 1) * j
    let p := H + 2 * t
    let K := 2 * ((2 : ℝ) ^ (1 + 4 * (H * j : ℕ) / α) *
      (1 + Real.log X) ^ (2 ^ (m * (H * j))))
    (∑ u ∈ Finset.Icc 1 M, ∑ s ∈ (Finset.Icc L U).filter (fun s => IsUnit (a : ZMod s)),
      ∑ n₁ ∈ dispersionProgression (N false) (Y false) u s a,
      ∑ n₂ ∈ dispersionProgression (N true) (Y true) u s a,
        ((u.divisors.card : ℝ) * s.divisors.card *
          dispersionAbsColumnWeight J A B u s a n₁ * dispersionAbsColumnWeight J A B u s a n₂) ^ H) ≤
      (64 * V ^ 2 * K ^ 2 * (D : ℝ) ^ (2 * t)) *
        (((M : ℝ) * U) / (L : ℝ) ^ 2) * (1 + Real.log X) ^ (2 * 2 ^ p) := by
  dsimp only
  let C : Bool → ℕ → ℕ → AffineColumn (Fin 2 ⊕ ι) :=
    fun b u s => { dispersionColumn A B (N b) (Y b) u s a with
      support := if IsUnit (a : ZMod s) then (dispersionColumn A B (N b) (Y b) u s a).support else ∅ }
  have hJ : (dispersionFactorSet J).Nonempty := ⟨Sum.inl 0, by simp [dispersionFactorSet]⟩
  have hsp (s : ℕ) (hs : s ∈ Finset.Icc L U) : 0 < s := lt_of_lt_of_le hL (Finset.mem_Icc.mp hs).1
  have hcolpos (b : Bool) (u s : ℕ) (hu : u ∈ Finset.Icc 1 M) (hs : s ∈ Finset.Icc L U)
      (j : Fin 2 ⊕ ι) (hj : j ∈ dispersionFactorSet J) (t : ℕ) (ht : t ∈ (C b u s).support) :
      ((C b u s).slope j : ℤ) * t + (C b u s).intercept j ≠ 0 := by
    let : NeZero s := ⟨(hsp s hs).ne'⟩
    have hunit : IsUnit (a : ZMod s) := by
      by_contra hnot
      simp only [C, ite_eq_right hnot, Finset.notMem_empty] at ht
    simp only [C, ite_eq_left hunit] at ht
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
    have hcop := coprime_of_product_congruence u s n a hunit (Finset.mem_filter.mp hn).2
    rw [dispersionColumn_value A B (N b) (Y b) u s n a hcop hn j]
    exact hnonzero b u s hu (Finset.mem_filter.mpr ⟨hs, hunit⟩) n hn j hj
  have hcolupper (b : Bool) (u s : ℕ) (hu : u ∈ Finset.Icc 1 M) (hs : s ∈ Finset.Icc L U)
      (j : Fin 2 ⊕ ι) (hj : j ∈ dispersionFactorSet J) (t : ℕ) (ht : t ∈ (C b u s).support) :
      ((((C b u s).slope j : ℤ) * t + (C b u s).intercept j).natAbs : ℝ) ≤ X := by
    let : NeZero s := ⟨(hsp s hs).ne'⟩
    have hunit : IsUnit (a : ZMod s) := by
      by_contra hnot
      simp only [C, ite_eq_right hnot, Finset.notMem_empty] at ht
    simp only [C, ite_eq_left hunit] at ht
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
    have hcop := coprime_of_product_congruence u s n a hunit (Finset.mem_filter.mp hn).2
    rw [dispersionColumn_value A B (N b) (Y b) u s n a hcop hn j]
    exact hupper b u s hu (Finset.mem_filter.mpr ⟨hs, hunit⟩) n hn j hj
  have hh := two_column_divisor_mean_abs (dispersionFactorSet J) hJ C M L U D m H
    hX hα hα' hm hL hV hM hU
    (fun b u s _hu hs => by
      intro t ht
      change t ∈ Finset.Ioc 0 (0 + (N b + Y b) / s)
      by_cases hunit : IsUnit (a : ZMod s)
      · simp only [C, ite_eq_left hunit] at ht
        simpa only [Nat.zero_add] using dispersionColumn_interval A B (N b) (Y b) u s a (hsp s hs) (hNs b s hs) ht
      · simp only [C, ite_eq_right hunit, Finset.notMem_empty] at ht)
    (fun b _u s _hu hs => hdensity b s hs)
    (fun b _u s _hu _hs => Nat.cast_div_le.trans (div_le_div_of_nonneg_right (hright b) (Nat.cast_nonneg s)))
    (fun b u s hu hs => dispersionColumn_slope J A B (N b) (Y b) u s D a
      (Finset.mem_Icc.mp hu).1 (hsp s hs) hD hA)
    hcolpos hcolupper
  have hinner (u s : ℕ) (hs : s ∈ Finset.Icc L U) :
      (if IsUnit (a : ZMod s) then (∑ n₁ ∈ dispersionProgression (N false) (Y false) u s a,
        ∑ n₂ ∈ dispersionProgression (N true) (Y true) u s a,
          ((u.divisors.card : ℝ) * s.divisors.card *
            dispersionAbsColumnWeight J A B u s a n₁ * dispersionAbsColumnWeight J A B u s a n₂) ^ H) else 0) =
      (∑ t₁ ∈ (C false u s).support, ∑ t₂ ∈ (C true u s).support,
        ((u.divisors.card : ℝ) * s.divisors.card *
          (C false u s).absWeight (dispersionFactorSet J) t₁ * (C true u s).absWeight (dispersionFactorSet J) t₂) ^ H) := by
    let : NeZero s := ⟨(hsp s hs).ne'⟩
    by_cases hunit : IsUnit (a : ZMod s)
    · rw [ite_eq_left hunit]
      by_cases hcop : u.Coprime s
      · simp only [C, ite_eq_left hunit]
        change _ = ∑ t₁ ∈ (dispersionProgression (N false) (Y false) u s a).image (fun n => n / s),
          ∑ t₂ ∈ (dispersionProgression (N true) (Y true) u s a).image (fun n => n / s), _
        rw [Finset.sum_image (dispersionProgression_quotient_inj _ _ u s a hcop)]
        apply Finset.sum_congr rfl
        intro n₁ hn₁
        rw [Finset.sum_image (dispersionProgression_quotient_inj _ _ u s a hcop)]
        apply Finset.sum_congr rfl
        intro n₂ hn₂
        rw [dispersionColumn_absWeight_at_quotient J A B (N false) (Y false) u s n₁ a hcop hn₁,
          dispersionColumn_absWeight_at_quotient J A B (N true) (Y true) u s n₂ a hcop hn₂]
      · have hP (b : Bool) : dispersionProgression (N b) (Y b) u s a = ∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          rintro ⟨n, hn⟩
          exact hcop (coprime_of_product_congruence u s n a hunit (Finset.mem_filter.mp hn).2)
        simp only [C, ite_eq_left hunit, dispersionColumn, hP false, Finset.image_empty, Finset.sum_empty]
    · simp only [C, ite_eq_right hunit, Finset.sum_empty]
  have heq :
      (∑ u ∈ Finset.Icc 1 M, ∑ s ∈ (Finset.Icc L U).filter (fun s => IsUnit (a : ZMod s)),
        ∑ n₁ ∈ dispersionProgression (N false) (Y false) u s a,
        ∑ n₂ ∈ dispersionProgression (N true) (Y true) u s a,
          ((u.divisors.card : ℝ) * s.divisors.card *
            dispersionAbsColumnWeight J A B u s a n₁ * dispersionAbsColumnWeight J A B u s a n₂) ^ H) =
      (∑ u ∈ Finset.Icc 1 M, ∑ s ∈ Finset.Icc L U,
        ∑ t₁ ∈ (C false u s).support, ∑ t₂ ∈ (C true u s).support,
          ((u.divisors.card : ℝ) * s.divisors.card *
            (C false u s).absWeight (dispersionFactorSet J) t₁ * (C true u s).absWeight (dispersionFactorSet J) t₂) ^ H) := by
    apply Finset.sum_congr rfl
    intro u _hu
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun s hs => hinner u s hs)
  rw [heq]
  simpa only [dispersionFactorSet_card] using hh

end Erdos287.AffineDivisorMean
