module

public import Erdos287.CuspNormalizer.MixedCoordinates
public import Mathlib.Data.ZMod.Units

/-! Genuine primitive bottom rows of Γ₀(uv)σ in its integral mixed coordinates. -/

@[expose] public section

namespace Erdos287.CuspNormalizer

open scoped MatrixGroups

/-- The bottom row `(√u·v·c,√u·d)` has precisely this integral primitivity condition. -/
def MixedRow (u v : ℕ) := {p : ℤ × ℤ // IsCoprime ((u : ℤ) * p.2) ((v : ℤ) * p.1)}

namespace Data

variable {u v : ℕ}

lemma mixedRow_isCoprime (r : Data u v) : IsCoprime ((u : ℤ) * r.d) ((v : ℤ) * r.c) := by
  refine ⟨r.a, -r.b, ?_⟩
  linear_combination r.bezout

def mixedRow (r : Data u v) : MixedRow u v := ⟨(r.c, r.d), mixedRow_isCoprime r⟩

lemma coprime_u_modulus (r : Data u v) : IsCoprime (u : ℤ) ((v : ℤ) * r.c) :=
  (mixedRow_isCoprime r).of_mul_left_left

lemma coprime_d_modulus (r : Data u v) : IsCoprime r.d ((v : ℤ) * r.c) :=
  (mixedRow_isCoprime r).of_mul_left_right

lemma c_ne_zero_of_one_lt_u (r : Data u v) (hu : 1 < u) : r.c ≠ 0 := by
  intro hc
  have hdiv : (u : ℤ) ∣ 1 := ⟨r.a * r.d, by simpa only [hc, mul_zero, sub_zero, mul_assoc] using r.bezout.symm⟩
  have hdivN : u ∣ 1 := by exact_mod_cast hdiv
  have he := Nat.eq_one_of_dvd_one hdivN
  omega

/-- Integral right translation is exactly translation in the mixed bottom-right coordinate. -/
def rightShift (r : Data u v) (k : ℤ) : Data u v where
  a := r.a
  b := r.b + (u : ℤ) * r.a * k
  c := r.c
  d := r.d + (v : ℤ) * r.c * k
  bezout := by linear_combination r.bezout

/-- Integral left translations preserve the actual mixed bottom row. -/
def leftShift (r : Data u v) (k : ℤ) : Data u v where
  a := r.a + (v : ℤ) * r.c * k
  b := r.b + (u : ℤ) * r.d * k
  c := r.c
  d := r.d
  bezout := by linear_combination r.bezout

lemma leftShift_mixedRow (r : Data u v) (k : ℤ) : (leftShift r k).mixedRow = r.mixedRow := rfl

end Data

namespace MixedRow

variable {u v : ℕ}

/-- The actual integral cusp datum selected by the row's Bézout relation. -/
noncomputable def datum (r : MixedRow u v) : Data u v :=
  let a := Classical.choose r.property
  let b := Classical.choose (Classical.choose_spec r.property)
  { a := a, b := -b, c := r.val.1, d := r.val.2,
    bezout := by
      have h := Classical.choose_spec (Classical.choose_spec r.property)
      dsimp only [a, b]
      linear_combination h }

@[simp] lemma datum_mixedRow (r : MixedRow u v) : r.datum.mixedRow = r := by
  apply Subtype.ext
  rfl

lemma mixedRow_surjective : Function.Surjective (Data.mixedRow (u := u) (v := v)) :=
  fun r => ⟨r.datum, datum_mixedRow r⟩

/-- All and only the primitive mixed rows occur in the actual Γ₀(uv)σ coset. -/
theorem exists_modularMatrix (w : Data u v) (hu : 0 < u) (r : MixedRow u v) :
    ∃ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 (u * v) ∧
      realEmbedding γ * w.element hu = r.datum.element hu :=
  ⟨Data.relativeElement w r.datum, Data.relativeElement_mem_Gamma0 w r.datum,
    Data.realEmbedding_relativeElement_mul w r.datum hu⟩

/-- For a positive natural modulus, the mixed bottom-right residue is an actual unit. -/
def residue {c : ℕ} (r : MixedRow u v) (hc : r.val.1 = (c : ℤ)) : (ZMod (v * c))ˣ :=
  ZMod.unitOfIsCoprime r.val.2 (by
    have h := r.property.of_mul_left_right
    simpa only [hc, Nat.cast_mul] using h)

lemma residue_coe {c : ℕ} (r : MixedRow u v) (hc : r.val.1 = (c : ℤ)) :
    (residue r hc : ZMod (v * c)) = (r.val.2 : ZMod (v * c)) := rfl

end MixedRow

end Erdos287.CuspNormalizer
