module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic

@[expose] public section

namespace Erdos287.CuspMultiplicity

/-- A separated finite family in a real interval has linear cardinality bound. -/
theorem card_mul_le_of_separated {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) {δ A B : ℝ} (hδ : 0 < δ) (hAB : A ≤ B)
    (hf : ∀ i ∈ s, A ≤ f i ∧ f i ≤ B)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |f i - f j|) :
    (s.card : ℝ) * δ ≤ B - A + δ := by
  induction s using Finset.induction_on_min_value f generalizing A B with
  | empty => simpa using (by linarith : (0 : ℝ) ≤ B - A + δ)
  | insert i s his hmin ih =>
    have hi := hf i (by simp)
    have hs : ∀ j ∈ s, f i + δ ≤ f j ∧ f j ≤ B := by
      intro j hj
      have hji : i ≠ j := by intro h; subst j; exact his hj
      have h := hsep i (by simp) j (by simp [hj]) hji
      rw [abs_of_nonpos (sub_nonpos.mpr (hmin j hj))] at h
      exact ⟨by linarith, (hf j (by simp [hj])).2⟩
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.card_insert_of_notMem his, Finset.card_empty,
        Nat.cast_one, zero_add, one_mul]
      linarith
    · obtain ⟨j, hj⟩ := hne
      have hAB' : f i + δ ≤ B := (hs j hj).1.trans (hs j hj).2
      have hsep' : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ ≤ |f j - f k| := by
        intro j hj k hk
        exact hsep j (by simp [hj]) k (by simp [hk])
      have h := ih hAB' hs hsep'
      rw [Finset.card_insert_of_notMem his, Nat.cast_add, Nat.cast_one]
      nlinarith

/-- Determinants control the distance between ordinary real arguments. -/
theorem abs_det_le_norm_mul_abs_arg_sub (z w : ℂ) :
    |z.re * w.im - z.im * w.re| ≤ ‖z‖ * ‖w‖ * |w.arg - z.arg| := by
  have heq : z.re * w.im - z.im * w.re =
      ‖z‖ * ‖w‖ * Real.sin (w.arg - z.arg) := by
    rw [Real.sin_sub]
    calc
      z.re * w.im - z.im * w.re =
          (‖z‖ * Real.cos z.arg) * (‖w‖ * Real.sin w.arg) -
          (‖z‖ * Real.sin z.arg) * (‖w‖ * Real.cos w.arg) := by
            rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg,
              Complex.norm_mul_sin_arg, Complex.norm_mul_cos_arg]
      _ = _ := by ring
  rw [heq, abs_mul, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Upper-half-plane vectors of bounded norm and separated determinants pack linearly. -/
theorem card_le_of_det_separated {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℂ) {l b : ℝ} (hl : 0 < l) (hb : 0 < b)
    (him : ∀ i ∈ s, 0 ≤ (v i).im)
    (hnorm : ∀ i ∈ s, ‖v i‖ ^ 2 ≤ 1 / b)
    (hdet : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      l ≤ |(v i).re * (v j).im - (v i).im * (v j).re|) :
    (s.card : ℝ) ≤ 1 + Real.pi / (l * b) := by
  have hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → l * b ≤ |(v i).arg - (v j).arg| := by
    intro i hi j hj hij
    have hiN := hnorm i hi
    have hjN := hnorm j hj
    have hn : ‖v i‖ * ‖v j‖ ≤ 1 / b := by
      have hprod : (‖v i‖ - ‖v j‖) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith
    have hd := (hdet i hi j hj hij).trans (abs_det_le_norm_mul_abs_arg_sub _ _)
    have h := mul_le_mul_of_nonneg_right hn (abs_nonneg ((v j).arg - (v i).arg))
    rw [abs_sub_comm] at hd h
    have h' : l ≤ (1 / b) * |(v i).arg - (v j).arg| := hd.trans h
    have := (le_div_iff₀ hb).mp (show l ≤ |(v i).arg - (v j).arg| / b by
      simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using h')
    exact this
  have hc := card_mul_le_of_separated s (fun i => (v i).arg) (mul_pos hl hb)
    Real.pi_pos.le
    (fun i hi => ⟨Complex.arg_nonneg_iff.mpr (him i hi), Complex.arg_le_pi _⟩) hsep
  calc
    (s.card : ℝ) ≤ (Real.pi + l * b) / (l * b) :=
      (le_div_iff₀ (mul_pos hl hb)).mpr (by simpa using hc)
    _ = 1 + Real.pi / (l * b) := by field_simp; ring

end Erdos287.CuspMultiplicity
