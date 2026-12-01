module

public import Erdos287.Poisson.Schwartz
public import Mathlib.Data.ZMod.Basic

/-! Poisson summation for actual integer congruence classes. -/

@[expose] public section

noncomputable section

open scoped SchwartzMap FourierTransform

namespace Erdos287.Poisson

/-- The smooth count of an integer congruence class. -/
def progression (f : 𝓢(ℝ, ℂ)) (q : ℕ) (a : ℤ) : ℂ :=
  ∑' n : ℤ, if n ≡ a [ZMOD q] then f n else 0

theorem summable_norm_progression (f : 𝓢(ℝ, ℂ)) (q : ℕ) (a : ℤ) :
    Summable (fun n : ℤ ↦ ‖if n ≡ a [ZMOD q] then f n else 0‖) := by
  apply (summable_norm_int f).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro n
  split_ifs <;> simp

/-- Reindexing the congruence class as its full affine integer lattice. -/
theorem progression_eq_tsum_affine (f : 𝓢(ℝ, ℂ)) {q : ℕ} (hq : 0 < q) (a : ℤ) :
    progression f q a = ∑' z : ℤ, f ((a : ℝ) + (q : ℝ) * z) := by
  classical
  let F : ℤ → ℂ := fun n ↦ if n ≡ a [ZMOD q] then f n else 0
  let g : ℤ → ℂ := fun z ↦ f ((a : ℝ) + (q : ℝ) * z)
  let i : Function.support g → ℤ := fun z ↦ a + (q : ℤ) * z.val
  have hi : Function.Injective i := by
    intro z z' hz
    apply Subtype.ext
    exact mul_left_cancel₀ (by exact_mod_cast hq.ne') (add_left_cancel hz)
  have hF : Function.support F ⊆ Set.range i := by
    intro n hn
    have hn' : n ≡ a [ZMOD q] ∧ f n ≠ 0 := by
      simpa only [F, Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] using hn
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hn'.1.symm
    have he : a + (q : ℤ) * z = n := by linarith
    have heR : (a : ℝ) + (q : ℝ) * z = n := by exact_mod_cast he
    have hg : z ∈ Function.support g := by
      simpa only [g, Function.mem_support, heR] using hn'.2
    exact ⟨⟨z, hg⟩, he⟩
  have hFg (z : Function.support g) : F (i z) = g z := by
    have hc : i z ≡ a [ZMOD q] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-z.val, by dsimp [i]; ring⟩
    simp only [F, hc, ite_eq_left, i, Int.cast_add, Int.cast_mul, Int.cast_natCast, g]
  exact tsum_eq_tsum_of_ne_zero_bij i hi hF hFg

/-- Arithmetic-progression Poisson summation, with a positive integer modulus. -/
theorem progression_poisson (f : 𝓢(ℝ, ℂ)) {q : ℕ} (hq : 0 < q) (a : ℤ) :
    progression f q a = (q : ℝ)⁻¹ • ∑' h : ℤ,
      (𝓕 f) ((h : ℝ) / (q : ℝ)) * fourier h ((a : ℝ) / (q : ℝ) : UnitAddCircle) := by
  rw [progression_eq_tsum_affine f hq a]
  exact tsum_affine f a (by exact_mod_cast hq)

/-- Arithmetic progression minus its integral density is exactly the nonzero-frequency sum. -/
theorem progression_sub_main (f : 𝓢(ℝ, ℂ)) {q : ℕ} (hq : 0 < q) (a : ℤ) :
    progression f q a - (q : ℝ)⁻¹ • (∫ x : ℝ, f x) =
      (q : ℝ)⁻¹ • ∑' h : ℤ, remainder f a q h := by
  rw [progression_eq_tsum_affine f hq a]
  exact tsum_affine_sub_main f a (by exact_mod_cast hq)

/-- Multiplication by a unit converts a root of `n*m = a` into a single residue class. -/
theorem linear_congruence_iff {q : ℕ} (u : (ZMod q)ˣ) (a : ZMod q) (m : ℤ) :
    (u : ZMod q) * (m : ZMod q) = a ↔
      (m : ZMod q) = (↑u⁻¹ : ZMod q) * a := by
  constructor
  · intro h
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using congrArg ((↑u⁻¹ : ZMod q) * ·) h
  · intro h
    rw [h, ← mul_assoc, Units.mul_inv, one_mul]

/-- The actual smooth sum for a linear root class has the Poisson expansion. -/
theorem linear_root_poisson (f : 𝓢(ℝ, ℂ)) {q : ℕ} (hq : 0 < q)
    (u : (ZMod q)ˣ) (a : ZMod q) :
    (∑' m : ℤ, if (u : ZMod q) * (m : ZMod q) = a then f m else 0) =
      (q : ℝ)⁻¹ • ∑' h : ℤ,
        (𝓕 f) ((h : ℝ) / (q : ℝ)) *
          fourier h (((((↑u⁻¹ : ZMod q) * a).val : ℕ) : ℝ) / (q : ℝ) : UnitAddCircle) := by
  let : NeZero q := ⟨hq.ne'⟩
  have he (m : ℤ) : (u : ZMod q) * (m : ZMod q) = a ↔
      m ≡ (((↑u⁻¹ : ZMod q) * a).val : ℤ) [ZMOD q] := by
    rw [linear_congruence_iff, ← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  simp_rw [he]
  exact progression_poisson f hq _

end Erdos287.Poisson
