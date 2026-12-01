module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Complex.Basic

/-! Actual Banach-space initial-value uniqueness for bounded operator-valued radial equations. -/

@[expose] public section

namespace Erdos287.KuznetsovRadial.VectorODE

noncomputable section

open Set
open scoped NNReal

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma system_lipschitz (Z : H →L[ℝ] H) {C : ℝ} (hC : 1 ≤ C) (hZ : ‖Z‖ ≤ C) :
    LipschitzWith ⟨C, zero_le_one.trans hC⟩ (fun x : H × H => (x.2, Z x.1)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change max (dist x.2 y.2) (dist (Z x.1) (Z y.1)) ≤ C * dist x y
  have hf : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hs : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  apply max_le
  · exact hs.trans (le_mul_of_one_le_left dist_nonneg hC)
  · rw [dist_eq_norm, ← map_sub]
    exact (Z.le_opNorm (x.1 - y.1)).trans
      (mul_le_mul hZ (by simpa only [dist_eq_norm] using hf) (norm_nonneg _) (zero_le_one.trans hC))

theorem eq_of_initial_data {V : ℝ → H →L[ℝ] H} {f f' g g' : ℝ → H} (hV : ContinuousOn V (Ioi (0 : ℝ)))
    (hf : ∀ y, 0 < y → HasDerivAt f (f' y) y)
    (hf' : ∀ y, 0 < y → HasDerivAt f' (V y (f y)) y)
    (hg : ∀ y, 0 < y → HasDerivAt g (g' y) y)
    (hg' : ∀ y, 0 < y → HasDerivAt g' (V y (g y)) y)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hfg : f t₀ = g t₀) (hfg' : f' t₀ = g' t₀) :
    ∀ y, 0 < y → f y = g y ∧ f' y = g' y := by
  intro y hy
  let lo : ℝ := min t₀ y / 2
  let hi : ℝ := max t₀ y + 1
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have htlo : lo < t₀ := by dsimp [lo]; linarith [min_le_left t₀ y, lt_min ht₀ hy]
  have hylo : lo < y := by dsimp [lo]; linarith [min_le_right t₀ y, lt_min ht₀ hy]
  have hthi : t₀ < hi := by dsimp [hi]; linarith [le_max_left t₀ y]
  have hyhi : y < hi := by dsimp [hi]; linarith [le_max_right t₀ y]
  have hnorm : ContinuousOn (fun t => ‖V t‖) (Icc lo hi) :=
    (hV.mono (fun t ht => hlo.trans_le ht.1)).norm
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hnorm
  let K : ℝ≥0 := ⟨max 1 C, zero_le_one.trans (le_max_left 1 C)⟩
  have hv (t : ℝ) (ht : t ∈ Ioo lo hi) :
      LipschitzOnWith K (fun x : H × H => (x.2, V t x.1)) univ := by
    apply (system_lipschitz (V t) (le_max_left 1 C) ?_).lipschitzOnWith
    exact (hC (mem_image_of_mem _ ⟨ht.1.le, ht.2.le⟩)).trans (le_max_right 1 C)
  have hsolF (t : ℝ) (ht : t ∈ Ioo lo hi) :
      HasDerivAt (fun t => (f t, f' t)) (f' t, V t (f t)) t ∧ (f t, f' t) ∈ univ := by
    exact ⟨(hf t (hlo.trans ht.1)).prodMk (hf' t (hlo.trans ht.1)), mem_univ _⟩
  have hsolG (t : ℝ) (ht : t ∈ Ioo lo hi) :
      HasDerivAt (fun t => (g t, g' t)) (g' t, V t (g t)) t ∧ (g t, g' t) ∈ univ := by
    exact ⟨(hg t (hlo.trans ht.1)).prodMk (hg' t (hlo.trans ht.1)), mem_univ _⟩
  have hEq := ODE_solution_unique_of_mem_Ioo hv ⟨htlo, hthi⟩ hsolF hsolG (Prod.ext hfg hfg')
  exact Prod.mk.inj (hEq ⟨hylo, hyhi⟩)

end

end Erdos287.KuznetsovRadial.VectorODE
