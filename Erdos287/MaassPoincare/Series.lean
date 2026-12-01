module

public import Erdos287.MaassPoincare.Cosets
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups
open CuspMultiplicity Matrix Matrix.SpecialLinearGroup

noncomputable section

/-- A Fourier seed of integral frequency at the width-one cusp infinity. -/
def seed (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) : ℂ :=
  φ z.im * Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I) * (z.re : ℂ))

lemma norm_seed (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    ‖seed n φ z‖ = ‖φ z.im‖ := by
  have hr : ((n : ℂ) * (2 * Real.pi * Complex.I) * (z.re : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  simp only [seed, norm_mul, Complex.norm_exp, hr, Real.exp_zero, mul_one]

lemma seed_translate (n k : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    seed n φ ((k : ℝ) +ᵥ z) = seed n φ z := by
  unfold seed
  rw [UpperHalfPlane.vadd_im, UpperHalfPlane.vadd_re]
  have he : (n : ℂ) * (2 * Real.pi * Complex.I) * (((k : ℝ) + z.re : ℝ) : ℂ) =
      (n : ℂ) * (2 * Real.pi * Complex.I) * (z.re : ℂ) +
      ((n * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma seed_eq_of_cosetRow_eq (n : ℤ) (φ : ℝ → ℂ) {g h : SL(2, ℤ)}
    (he : cosetRow g = cosetRow h) (z : UpperHalfPlane) :
    seed n φ (g • z) = seed n φ (h • z) := by
  obtain ⟨k, hk⟩ := exists_translation_of_cosetRow_eq he
  rw [hk, seed_translate]

/-- The summand is independent of the representative in the actual cusp-infinity coset. -/
def term {N : ℕ} (n : ℤ) (φ : ℝ → ℂ) (q : CuspCoset N) (z : UpperHalfPlane) : ℂ :=
  Quotient.lift (fun g : CongruenceSubgroup.Gamma0 N => seed n φ (g.val • z))
    (fun _ _ he => seed_eq_of_cosetRow_eq n φ he z) q

@[simp] lemma term_mk {N : ℕ} (n : ℤ) (φ : ℝ → ℂ)
    (g : CongruenceSubgroup.Gamma0 N) (z : UpperHalfPlane) :
    term n φ (mkCoset g) z = seed n φ (g.val • z) := rfl

lemma term_smul {N : ℕ} (n : ℤ) (φ : ℝ → ℂ)
    (a : CongruenceSubgroup.Gamma0 N) (q : CuspCoset N) (z : UpperHalfPlane) :
    term n φ q (a.val • z) = term n φ (rightEquiv a q) z := by
  induction q using Quotient.inductionOn with | h g =>
    change seed n φ (g.val • (a.val • z)) = seed n φ ((g * a).val • z)
    rw [Subgroup.coe_mul, mul_smul]

/-- The weight-zero Poincaré series at infinity for the actual group `Γ₀(N)`. -/
def series (N : ℕ) (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) : ℂ :=
  ∑' q : CuspCoset N, term n φ q z

/-- Actual `Γ₀(N)` automorphy, by the concrete permutation of cusp cosets. -/
lemma series_invariant {N : ℕ} (n : ℤ) (φ : ℝ → ℂ)
    (a : CongruenceSubgroup.Gamma0 N) (z : UpperHalfPlane) :
    series N n φ (a.val • z) = series N n φ z := by
  unfold series
  simp_rw [term_smul n φ a]
  exact (rightEquiv a).tsum_eq _

/-- Height of the modular image represented by a cusp coset. -/
def height {N : ℕ} (q : CuspCoset N) (z : UpperHalfPlane) : ℝ :=
  imageHeight z.re z.im (row q)

lemma imageHeight_cosetRow (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    imageHeight z.re z.im (cosetRow g) = (g • z).im := by
  rw [← imageHeight_modularBottomRow]
  classical
  unfold cosetRow positiveRepresentative
  split_ifs
  · rfl
  · dsimp [imageHeight, modularBottomRow]
    push_cast
    congr 1
    ring

@[simp] lemma height_mk {N : ℕ} (g : CongruenceSubgroup.Gamma0 N) (z : UpperHalfPlane) :
    height (mkCoset g) z = (g.val • z).im := imageHeight_cosetRow g.val z

lemma norm_term {N : ℕ} (n : ℤ) (φ : ℝ → ℂ) (q : CuspCoset N) (z : UpperHalfPlane) :
    ‖term n φ q z‖ = ‖φ (height q z)‖ := by
  induction q using Quotient.inductionOn with | h g =>
    change ‖seed n φ (g.val • z)‖ = ‖φ (height (mkCoset g) z)‖
    rw [norm_seed, height_mk]

lemma row_properties {N : ℕ} (q : CuspCoset N) :
    IsCoprime (row q).1 (row q).2 ∧ PositiveRow (row q) ∧ (N : ℤ) ∣ (row q).1 := by
  induction q using Quotient.inductionOn with | h g =>
    refine ⟨cosetRow_coprime g.val, cosetRow_positive g.val, ?_⟩
    have hg : (N : ℤ) ∣ g.val 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 g.property
    change (N : ℤ) ∣ (positiveRepresentative (modularBottomRow g.val)).1
    unfold positiveRepresentative
    split_ifs <;> simpa [modularBottomRow] using hg

/-- Only finitely many cusp cosets send a fixed point above a positive height. -/
lemma finite_height_ge {N : ℕ} (hN : 0 < N) (z : UpperHalfPlane)
    {b : ℝ} (hb : 0 < b) : {q : CuspCoset N | b ≤ height q z}.Finite := by
  apply Set.Finite.of_injOn (f := row) (t := primitiveBottomRows z.re z.im b N)
    (fun q hq => ⟨(row_properties q).1, (row_properties q).2.1,
      (row_properties q).2.2, hq⟩) row_injective.injOn
  exact finite_primitiveBottomRows z.re z.im_pos hb hN

/-- A seed supported above `b` has finitely many nonzero Poincaré summands at every point. -/
lemma term_hasFiniteSupport {N : ℕ} (hN : 0 < N) (n : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hφ : ∀ y, φ y ≠ 0 → b ≤ y) (z : UpperHalfPlane) :
    (Function.support (fun q : CuspCoset N => term n φ q z)).Finite := by
  apply (finite_height_ge hN z hb).subset
  intro q hq
  induction q using Quotient.inductionOn with | h g =>
    change b ≤ height (mkCoset g) z
    rw [height_mk]
    apply hφ
    intro hzero
    apply hq
    change seed n φ (g.val • z) = 0
    simp only [seed, hzero, zero_mul]

/-- Absolute convergence of the actual weight-zero Poincaré series. -/
lemma summable_norm_term {N : ℕ} (hN : 0 < N) (n : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hφ : ∀ y, φ y ≠ 0 → b ≤ y) (z : UpperHalfPlane) :
    Summable (fun q : CuspCoset N => ‖term n φ q z‖) := by
  apply summable_of_hasFiniteSupport
  change (Function.support (fun q : CuspCoset N => ‖term n φ q z‖)).Finite
  apply (term_hasFiniteSupport hN n φ hb hφ z).subset
  intro q hq hzero
  change term n φ q z = 0 at hzero
  change ‖term n φ q z‖ ≠ 0 at hq
  exact hq (by rw [hzero, norm_zero])

lemma summable_term {N : ℕ} (hN : 0 < N) (n : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hφ : ∀ y, φ y ≠ 0 → b ≤ y) (z : UpperHalfPlane) :
    Summable (fun q : CuspCoset N => term n φ q z) :=
  summable_of_hasFiniteSupport (term_hasFiniteSupport hN n φ hb hφ z)

end

end Erdos287.MaassPoincare
