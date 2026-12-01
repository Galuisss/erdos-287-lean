module

public import Erdos287.CuspMultiplicity.Modular
public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups
open CuspMultiplicity Matrix Matrix.SpecialLinearGroup

noncomputable section

/-- The sign representative of a nonzero integer row. -/
def positiveRepresentative (r : ℤ × ℤ) : ℤ × ℤ := by
  classical
  exact if PositiveRow r then r else (-r.1, -r.2)

lemma positive_positiveRepresentative {r : ℤ × ℤ} (hr : IsCoprime r.1 r.2) :
    PositiveRow (positiveRepresentative r) := by
  have hn : r.1 ≠ 0 ∨ r.2 ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨a, b, hab⟩ := hr
    simp [h.1, h.2] at hab
  dsimp [positiveRepresentative]
  split_ifs with hp
  · exact hp
  · simp only [PositiveRow] at hp ⊢
    omega

lemma coprime_positiveRepresentative {r : ℤ × ℤ} (hr : IsCoprime r.1 r.2) :
    IsCoprime (positiveRepresentative r).1 (positiveRepresentative r).2 := by
  dsimp [positiveRepresentative]
  split_ifs
  · exact hr
  · exact hr.neg_neg

/-- The actual bottom row of a modular matrix, modulo its central sign. -/
def cosetRow (g : SL(2, ℤ)) : ℤ × ℤ := positiveRepresentative (modularBottomRow g)

lemma cosetRow_positive (g : SL(2, ℤ)) : PositiveRow (cosetRow g) :=
  positive_positiveRepresentative (isCoprime_modularBottomRow g)

lemma cosetRow_coprime (g : SL(2, ℤ)) : IsCoprime (cosetRow g).1 (cosetRow g).2 :=
  coprime_positiveRepresentative (isCoprime_modularBottomRow g)

lemma cosetRow_eq_iff (g h : SL(2, ℤ)) :
    cosetRow g = cosetRow h ↔ g 1 0 * h 1 1 - g 1 1 * h 1 0 = 0 := by
  classical
  constructor
  · intro he
    by_cases hg : PositiveRow (modularBottomRow g) <;>
      by_cases hh : PositiveRow (modularBottomRow h) <;>
      simp only [modularBottomRow] at hg hh <;>
      simp only [cosetRow, positiveRepresentative, hg, hh, ↓reduceIte,
        modularBottomRow, Prod.mk.injEq] at he <;> rcases he with ⟨hc, hd⟩ <;>
      nlinarith [congrArg (fun t : ℤ => t * h 1 1) hc,
        congrArg (fun t : ℤ => t * h 1 0) hd]
  · intro he
    apply eq_of_primitive_det_eq_zero (cosetRow_coprime g) (cosetRow_coprime h)
      (cosetRow_positive g) (cosetRow_positive h)
    by_cases hg : PositiveRow (modularBottomRow g) <;>
      by_cases hh : PositiveRow (modularBottomRow h) <;>
      simp only [modularBottomRow] at hg hh <;>
      simp only [cosetRow, positiveRepresentative, hg, hh, ↓reduceIte, modularBottomRow] <;>
      nlinarith

lemma cosetRow_mul_eq {g h : SL(2, ℤ)} (he : cosetRow g = cosetRow h)
    (a : SL(2, ℤ)) : cosetRow (g * a) = cosetRow (h * a) := by
  apply (cosetRow_eq_iff _ _).2
  have he' := (cosetRow_eq_iff g h).1 he
  have ha := a.property
  simp only [Matrix.det_fin_two] at ha
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  nlinarith

/-- Width-one cusp-infinity left cosets in the actual congruence group `Γ₀(N)`.
The sign-normalized primitive bottom row identifies `Γ∞ \ Γ₀(N)`. -/
def cuspSetoid (N : ℕ) : Setoid (CongruenceSubgroup.Gamma0 N) :=
  ⟨fun g h => cosetRow g.val = cosetRow h.val,
    ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩⟩

abbrev CuspCoset (N : ℕ) := Quotient (cuspSetoid N)

def mkCoset {N : ℕ} (g : CongruenceSubgroup.Gamma0 N) : CuspCoset N :=
  Quotient.mk _ g

/-- Positive primitive bottom row of a cusp-infinity coset. -/
def row {N : ℕ} : CuspCoset N → ℤ × ℤ :=
  Quotient.lift (fun g => cosetRow g.val) (fun _ _ h => h)

@[simp] lemma row_mk {N : ℕ} (g : CongruenceSubgroup.Gamma0 N) :
    row (mkCoset g) = cosetRow g.val := rfl

lemma row_injective {N : ℕ} : Function.Injective (row (N := N)) := by
  intro q r
  induction q using Quotient.inductionOn with | h g =>
    induction r using Quotient.inductionOn with | h h =>
      exact fun he => Quotient.sound he

instance {N : ℕ} : Countable (CuspCoset N) :=
  row_injective.countable

/-- Right multiplication is the permutation of `Γ∞ \ Γ₀(N)` used for automorphy. -/
def rightEquiv {N : ℕ} (a : CongruenceSubgroup.Gamma0 N) : CuspCoset N ≃ CuspCoset N where
  toFun := Quotient.map (fun g => g * a) (fun _ _ he => cosetRow_mul_eq he a.val)
  invFun := Quotient.map (fun g => g * a⁻¹) (fun _ _ he => cosetRow_mul_eq he a.val⁻¹)
  left_inv q := by
    induction q using Quotient.inductionOn with | h g =>
      change mkCoset ((g * a) * a⁻¹) = mkCoset g
      rw [mul_inv_cancel_right]
  right_inv q := by
    induction q using Quotient.inductionOn with | h g =>
      change mkCoset ((g * a⁻¹) * a) = mkCoset g
      rw [inv_mul_cancel_right]

@[simp] lemma rightEquiv_mk {N : ℕ} (a g : CongruenceSubgroup.Gamma0 N) :
    rightEquiv a (mkCoset g) = mkCoset (g * a) := rfl

/-- Equality of the concrete cusp cosets gives the actual translation relating the two images. -/
lemma exists_translation_of_cosetRow_eq {g h : SL(2, ℤ)}
    (he : cosetRow g = cosetRow h) :
    ∃ n : ℤ, ∀ z : UpperHalfPlane, g • z = (n : ℝ) +ᵥ (h • z) := by
  have hc : (g * h⁻¹) 1 0 = 0 := by
    have he' := (cosetRow_eq_iff g h).1 he
    rw [coe_mul]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simpa [SL2_inv_expl, sub_eq_add_neg] using he'
  obtain ⟨n, hn⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hc
  refine ⟨n, fun z => ?_⟩
  rw [← UpperHalfPlane.modular_T_zpow_smul, ← hn, mul_smul, inv_smul_smul]

end

end Erdos287.MaassPoincare
