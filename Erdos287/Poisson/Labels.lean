module

public import Erdos287.Poisson.Arithmetic

/-! Finite weighted unions of residue classes and their exact Fourier remainder. -/

@[expose] public section

noncomputable section

open scoped SchwartzMap FourierTransform

namespace Erdos287.Poisson

/-- Finite Fourier coefficient of the actual root-label set. -/
def labelPhase (q : ℕ) (R : Finset (ZMod q)) (w : ZMod q → ℂ) (h : ℤ) : ℂ :=
  ∑ a ∈ R, w a * fourier h ((a.val : ℝ) / (q : ℝ) : UnitAddCircle)

/-- The smooth count of the weighted union of root classes. -/
def labelCount (f : 𝓢(ℝ, ℂ)) (q : ℕ) (R : Finset (ZMod q)) (w : ZMod q → ℂ) : ℂ := by
  classical
  exact ∑' n : ℤ, if (n : ZMod q) ∈ R then w (n : ZMod q) * f n else 0

theorem label_indicator_eq_sum {q : ℕ} [NeZero q]
    (R : Finset (ZMod q)) (w : ZMod q → ℂ) (f : ℝ → ℂ) (n : ℤ) :
    (if (n : ZMod q) ∈ R then w (n : ZMod q) * f n else 0) =
      ∑ a ∈ R, if n ≡ (a.val : ℤ) [ZMOD q] then w a * f n else 0 := by
  classical
  have he (a : ZMod q) : n ≡ (a.val : ℤ) [ZMOD q] ↔ (n : ZMod q) = a := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  simp_rw [he]
  simp

theorem summable_label_term (f : 𝓢(ℝ, ℂ)) (q : ℕ) (a : ZMod q) (w : ZMod q → ℂ) :
    Summable (fun n : ℤ ↦ if n ≡ (a.val : ℤ) [ZMOD q] then w a * f n else 0) := by
  simpa only [mul_ite, mul_zero] using
    ((summable_norm_progression f q (a.val : ℤ)).of_norm.mul_left (w a))

/-- Every actual weighted root-class union is absolutely summable. -/
theorem summable_norm_labelCount (f : 𝓢(ℝ, ℂ)) {q : ℕ} (hq : 0 < q)
    (R : Finset (ZMod q)) (w : ZMod q → ℂ) :
    Summable (fun n : ℤ ↦
      ‖if (n : ZMod q) ∈ R then w (n : ZMod q) * f n else 0‖) := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  simpa only [← label_indicator_eq_sum R w f] using
    (summable_sum (s := R) (fun a _ ↦ summable_label_term f q a w)).norm

/-- Disjoint residue classes give the actual union, with arbitrary complex label weights. -/
theorem labelCount_eq_sum_progression (f : 𝓢(ℝ, ℂ)) {q : ℕ} (hq : 0 < q)
    (R : Finset (ZMod q)) (w : ZMod q → ℂ) :
    labelCount f q R w = ∑ a ∈ R, w a * progression f q (a.val : ℤ) := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  unfold labelCount
  simp_rw [label_indicator_eq_sum R w f]
  rw [Summable.tsum_finsetSum (fun a _ ↦ summable_label_term f q a w)]
  apply Finset.sum_congr rfl
  intro a _
  simp only [progression, ← tsum_mul_left, mul_ite, mul_zero]

/-- Absolute convergence after combining all finite root labels into one Fourier coefficient. -/
theorem summable_norm_labelFrequency (f : 𝓢(ℝ, ℂ)) {q : ℕ} (hq : 0 < q)
    (R : Finset (ZMod q)) (w : ZMod q → ℂ) :
    Summable (fun h : ℤ ↦ ‖(𝓕 f) ((h : ℝ) / (q : ℝ)) * labelPhase q R w h‖) := by
  have hs (a : ZMod q) : Summable (fun h : ℤ ↦
      w a * ((𝓕 f) ((h : ℝ) / (q : ℝ)) *
        fourier h ((a.val : ℝ) / (q : ℝ) : UnitAddCircle))) :=
    (summable_norm_frequency f a.val (by exact_mod_cast hq)).of_norm.mul_left (w a)
  apply ((summable_sum (s := R) (fun a _ ↦ hs a)).congr ?_).norm
  intro h
  simp only [labelPhase, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Poisson summation for a finite weighted union of root classes. -/
theorem labelCount_poisson (f : 𝓢(ℝ, ℂ)) {q : ℕ} (hq : 0 < q)
    (R : Finset (ZMod q)) (w : ZMod q → ℂ) :
    labelCount f q R w = (q : ℝ)⁻¹ • ∑' h : ℤ,
      (𝓕 f) ((h : ℝ) / (q : ℝ)) * labelPhase q R w h := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hs (a : ZMod q) : Summable (fun h : ℤ ↦
      w a * ((𝓕 f) ((h : ℝ) / (q : ℝ)) *
        fourier h ((a.val : ℝ) / (q : ℝ) : UnitAddCircle))) :=
    (summable_norm_frequency f a.val hqR).of_norm.mul_left (w a)
  have he := Summable.tsum_finsetSum (s := R) (fun a _ ↦ hs a)
  rw [labelCount_eq_sum_progression f hq]
  simp_rw [progression_poisson f hq, mul_smul_comm, ← Finset.smul_sum,
    ← tsum_mul_left]
  congr 1
  simp only [Int.cast_natCast]
  rw [← he]
  apply tsum_congr
  intro h
  simp only [labelPhase, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

@[simp] theorem labelPhase_zero (q : ℕ) (R : Finset (ZMod q)) (w : ZMod q → ℂ) :
    labelPhase q R w 0 = ∑ a ∈ R, w a := by simp [labelPhase]

/-- The nonzero-frequency sum for the complete finite root set. -/
def labelRemainder (f : 𝓢(ℝ, ℂ)) (q : ℕ) (R : Finset (ZMod q))
    (w : ZMod q → ℂ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else (𝓕 f) ((h : ℝ) / (q : ℝ)) * labelPhase q R w h

theorem summable_norm_labelRemainder (f : 𝓢(ℝ, ℂ)) {q : ℕ} (hq : 0 < q)
    (R : Finset (ZMod q)) (w : ZMod q → ℂ) :
    Summable (fun h : ℤ ↦ ‖labelRemainder f q R w h‖) := by
  apply (summable_norm_labelFrequency f hq R w).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro h
  by_cases hh : h = 0
  · simp only [labelRemainder, hh, ite_eq_left, norm_zero]
    exact norm_nonneg _
  · simp [labelRemainder, hh]

/-- Weighted zero-frequency density and the complete nonzero-frequency error. -/
theorem labelCount_sub_main (f : 𝓢(ℝ, ℂ)) {q : ℕ} (hq : 0 < q)
    (R : Finset (ZMod q)) (w : ZMod q → ℂ) :
    labelCount f q R w -
        (q : ℝ)⁻¹ • ((∫ x : ℝ, f x) * ∑ a ∈ R, w a) =
      (q : ℝ)⁻¹ • ∑' h : ℤ, labelRemainder f q R w h := by
  classical
  let g : ℤ → ℂ := fun h ↦ (𝓕 f) ((h : ℝ) / (q : ℝ)) * labelPhase q R w h
  have hs : Summable (Function.update g 0 0) := by
    apply (summable_norm_labelRemainder f hq R w).of_norm.congr
    intro h
    by_cases hh : h = 0 <;> simp [g, labelRemainder, hh]
  rw [labelCount_poisson f hq]
  change (q : ℝ)⁻¹ • (∑' h : ℤ, g h) - _ = _
  rw [Summable.tsum_eq_add_tsum_ite' 0 hs, smul_add]
  simp only [g, Int.cast_zero, zero_div, fourier_zero, labelPhase_zero,
    add_sub_cancel_left, labelRemainder]

end Erdos287.Poisson
