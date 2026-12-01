import Erdos287.RatioAverage.LowBudget

/-! Finite interval convolution and its longest-factor character estimate. -/

namespace Erdos287.RatioAverage

open scoped Classical

theorem norm_sum_mul_window_le {f : ℕ → ℂ} {L U : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hinterval : ∀ l u : ℕ, L ≤ l → l ≤ u → u ≤ U → ‖∑ n ∈ Finset.Icc l u, f n‖ ≤ K)
    (A B P : ℕ) :
    ‖∑ n ∈ (Finset.Icc L U).filter (fun n => A ≤ n * P ∧ n * P ≤ B), f n‖ ≤ K := by
  classical
  let S := (Finset.Icc L U).filter (fun n => A ≤ n * P ∧ n * P ≤ B)
  by_cases hS : S.Nonempty
  · have hmin := Finset.mem_filter.mp (S.min'_mem hS)
    have hmax := Finset.mem_filter.mp (S.max'_mem hS)
    have hSinterval : S = Finset.Icc (S.min' hS) (S.max' hS) := by
      ext n
      constructor
      · intro hn
        exact Finset.mem_Icc.mpr ⟨S.min'_le n hn, S.le_max' n hn⟩
      · intro hn
        have hbetween := Finset.mem_Icc.mp hn
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmin.1).1.trans hbetween.1,
          hbetween.2.trans (Finset.mem_Icc.mp hmax.1).2⟩, ?_⟩
        exact ⟨hmin.2.1.trans (Nat.mul_le_mul_right P hbetween.1),
          (Nat.mul_le_mul_right P hbetween.2).trans hmax.2.2⟩
    change ‖∑ n ∈ S, f n‖ ≤ K
    rw [hSinterval]
    exact hinterval _ _ (Finset.mem_Icc.mp hmin.1).1
      (S.min'_le _ (S.max'_mem hS)) (Finset.mem_Icc.mp hmax.1).2
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    change ‖∑ n ∈ S, f n‖ ≤ K
    rw [he, Finset.sum_empty, norm_zero]
    exact hK

/-- The actual finite multiplicative convolution carried by an index family. -/
noncomputable def finiteConvolution {ι : Type*} (s : Finset ι)
    (p : ι → ℕ) (w : ι → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ s, if p i = n then w i else 0

theorem finiteConvolution_transform {ι : Type*} (s : Finset ι) (p : ι → ℕ)
    (w : ι → ℂ) (t : Finset ℕ) (F : ℕ → ℂ) :
    (∑ n ∈ t, finiteConvolution s p w n * F n) =
      ∑ i ∈ s, if p i ∈ t then w i * F (p i) else 0 := by
  classical
  simp_rw [finiteConvolution, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _hi
  exact Finset.sum_ite_eq t (p i) (fun n => w i * F n)

/-- One distinguished interval factor convolved with a finite family of complementary products. -/
noncomputable def intervalConvolution {ι : Type*} (s : Finset ι)
    (p : ι → ℕ) (g : ι → ℂ) (f : ℕ → ℂ) (L U A B n : ℕ) : ℂ :=
  if A ≤ n ∧ n ≤ B then
    finiteConvolution (s ×ˢ Finset.Icc L U) (fun i => i.2 * p i.1) (fun i => f i.2 * g i.1) n
  else 0

theorem intervalConvolution_characterSum {ι : Type*} (s : Finset ι)
    (p : ι → ℕ) (g : ι → ℂ) (f : ℕ → ℂ) (L U A B N d : ℕ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    characterSum (Finset.Icc 1 N)
      (fun n => if Nat.Coprime n d then intervalConvolution s p g f L U A B n else 0) χ =
      ∑ i ∈ s, (g i * (if Nat.Coprime (p i) d then χ (p i : ZMod q) else 0)) *
        (∑ m ∈ (Finset.Icc L U).filter
          (fun m => max 1 A ≤ m * p i ∧ m * p i ≤ min N B),
          (if Nat.Coprime m d then f m else 0) * χ (m : ZMod q)) := by
  classical
  have hpoint (n : ℕ) :
      (if Nat.Coprime n d then intervalConvolution s p g f L U A B n else 0) * χ (n : ZMod q) =
        finiteConvolution (s ×ˢ Finset.Icc L U) (fun i => i.2 * p i.1) (fun i => f i.2 * g i.1) n *
          (if A ≤ n ∧ n ≤ B ∧ Nat.Coprime n d then χ (n : ZMod q) else 0) := by
    unfold intervalConvolution
    split_ifs <;> simp_all
  simp_rw [characterSum, hpoint]
  rw [finiteConvolution_transform, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _hm
  have hwin : (m * p i ∈ Finset.Icc 1 N ∧ A ≤ m * p i ∧ m * p i ≤ B) ↔
      max 1 A ≤ m * p i ∧ m * p i ≤ min N B := by
    simp only [Finset.mem_Icc, max_le_iff, le_min_iff]
    tauto
  by_cases hW : max 1 A ≤ m * p i ∧ m * p i ≤ min N B
  · have hh := hwin.mpr hW
    by_cases hm : Nat.Coprime m d <;> by_cases hp : Nat.Coprime (p i) d
    · simp only [ite_eq_left hh.1, ite_eq_left (show A ≤ m * p i ∧ m * p i ≤ B ∧ Nat.Coprime (m * p i) d
        from ⟨hh.2.1, hh.2.2, hm.mul_left hp⟩), ite_eq_left hW, ite_eq_left hm, ite_eq_left hp,
        Nat.cast_mul, map_mul]
      ring
    · simp [hh.1, hh.2.1, hh.2.2, hW, hp, Nat.coprime_mul_iff_left]
    · simp [hh.1, hh.2.1, hh.2.2, hW, hm, Nat.coprime_mul_iff_left]
    · simp [hh.1, hh.2.1, hh.2.2, hW, hm, hp, Nat.coprime_mul_iff_left]
  · have hh : ¬ (m * p i ∈ Finset.Icc 1 N ∧ A ≤ m * p i ∧ m * p i ≤ B) :=
      fun hh => hW (hwin.mp hh)
    by_cases hn : m * p i ∈ Finset.Icc 1 N
    · have hh' : ¬ (A ≤ m * p i ∧ m * p i ≤ B) := fun h => hh ⟨hn, h⟩
      simp only [ite_eq_left hn, ite_eq_right hW]
      simp [show ¬ (A ≤ m * p i ∧ m * p i ≤ B ∧ Nat.Coprime (m * p i) d) from fun h => hh' ⟨h.1, h.2.1⟩]
    · simp only [ite_eq_right hn, ite_eq_right hW]

/-- A uniform bound for the distinguished interval factor passes to the actual convolution. -/
theorem norm_intervalConvolution_characterSum_le {ι : Type*} (s : Finset ι)
    (p : ι → ℕ) (g : ι → ℂ) (f : ℕ → ℂ) (L U A B N d : ℕ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {K : ℝ} (hK : 0 ≤ K)
    (hinterval : ∀ l u : ℕ, L ≤ l → l ≤ u → u ≤ U →
      ‖∑ n ∈ Finset.Icc l u, (if Nat.Coprime n d then f n else 0) * χ (n : ZMod q)‖ ≤ K) :
    ‖characterSum (Finset.Icc 1 N)
      (fun n => if Nat.Coprime n d then intervalConvolution s p g f L U A B n else 0) χ‖ ≤
        (∑ i ∈ s, ‖g i‖) * K := by
  rw [intervalConvolution_characterSum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ s, ‖g i‖ * K := by
      apply Finset.sum_le_sum
      intro i _hi
      rw [norm_mul, norm_mul]
      have hc : ‖(if Nat.Coprime (p i) d then χ (p i : ZMod q) else 0)‖ ≤ 1 := by
        split_ifs
        · exact χ.norm_le_one _
        · simp
      have hinner := norm_sum_mul_window_le hK hinterval (max 1 A) (min N B) (p i)
      exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) hc) hinner (norm_nonneg _) (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

end Erdos287.RatioAverage
