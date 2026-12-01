module

public import Erdos287.MaassPoincare.MixedCuspGeometry

/-! Exact reindexing of the genuine cusp cosets by positive mixed primitive rows. -/

@[expose] public section

namespace Erdos287.MaassPoincare

noncomputable section

open CuspNormalizer CuspMultiplicity
open scoped MatrixGroups

lemma positiveRepresentative_eq_iff_det_zero {p q : ℤ × ℤ}
    (hp : IsCoprime p.1 p.2) (hq : IsCoprime q.1 q.2) :
    positiveRepresentative p = positiveRepresentative q ↔ p.1 * q.2 - p.2 * q.1 = 0 := by
  constructor
  · intro he
    have hc := congrArg Prod.fst he
    have hd := congrArg Prod.snd he
    by_cases hp0 : PositiveRow p <;> by_cases hq0 : PositiveRow q <;>
      simp only [positiveRepresentative, hp0, hq0, ↓reduceIte] at hc hd <;>
      nlinarith [congrArg (fun t : ℤ => t * q.2) hc, congrArg (fun t : ℤ => t * q.1) hd]
  · intro he
    apply eq_of_primitive_det_eq_zero (coprime_positiveRepresentative hp) (coprime_positiveRepresentative hq)
      (positive_positiveRepresentative hp) (positive_positiveRepresentative hq)
    by_cases hp0 : PositiveRow p <;> by_cases hq0 : PositiveRow q <;>
      simp only [positiveRepresentative, hp0, hq0, ↓reduceIte] <;> nlinarith

lemma mixedRow_coprime {u v : ℕ} (r : Data u v) : IsCoprime r.c r.d :=
  r.mixedRow_isCoprime.of_mul_left_right.of_mul_right_right.symm

lemma relativeElement_cross {u v : ℕ} (w r s : Data u v) :
    Data.relativeElement w r 1 0 * Data.relativeElement w s 1 1 -
      Data.relativeElement w r 1 1 * Data.relativeElement w s 1 0 =
        (u : ℤ) * v * (r.c * s.d - r.d * s.c) := by
  simp only [Data.relativeElement, Data.relativeMatrix, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.head_cons, Matrix.head_fin_const]
  linear_combination (u : ℤ) * v * (r.c * s.d - r.d * s.c) * w.bezout

lemma relativeElement_cosetRow_iff {u v : ℕ} (w r s : Data u v) (hu : 0 < u) (hv : 0 < v) :
    cosetRow (Data.relativeElement w r) = cosetRow (Data.relativeElement w s) ↔
      positiveRepresentative (r.c, r.d) = positiveRepresentative (s.c, s.d) := by
  rw [cosetRow_eq_iff, relativeElement_cross, positiveRepresentative_eq_iff_det_zero (mixedRow_coprime r) (mixedRow_coprime s)]
  have hnonzero : (u : ℤ) * v ≠ 0 := mul_ne_zero (by exact_mod_cast hu.ne') (by exact_mod_cast hv.ne')
  exact mul_eq_zero.trans (or_iff_right hnonzero)

/-- A sign-normalized primitive mixed bottom row. -/
def MixedPositiveRow (u v : ℕ) :=
  {r : ℤ × ℤ // IsCoprime ((u : ℤ) * r.2) ((v : ℤ) * r.1) ∧ PositiveRow r}

namespace MixedPositiveRow

variable {u v : ℕ}

def datum (r : MixedPositiveRow u v) : Data u v := MixedRow.datum (⟨r.val, r.property.1⟩ : MixedRow u v)

lemma datum_row (r : MixedPositiveRow u v) : (r.datum.c, r.datum.d) = r.val := rfl

lemma datum_positiveRepresentative (r : MixedPositiveRow u v) :
    positiveRepresentative (r.datum.c, r.datum.d) = r.val := by
  rw [datum_row]
  simp only [positiveRepresentative, r.property.2, ↓reduceIte]

/-- The actual Γ∞\Γ₀ coset selected by this mixed row at the specified cusp. -/
def coset (w : Data u v) (r : MixedPositiveRow u v) : CuspCoset (u * v) :=
  mkCoset ⟨Data.relativeElement w r.datum, Data.relativeElement_mem_Gamma0 w r.datum⟩

lemma coset_injective (w : Data u v) (hu : 0 < u) (hv : 0 < v) : Function.Injective (coset w) := by
  intro r s he
  have hr := congrArg (row (N := u * v)) he
  have hh : cosetRow (Data.relativeElement w r.datum) = cosetRow (Data.relativeElement w s.datum) := hr
  rw [relativeElement_cosetRow_iff w _ _ hu hv, datum_positiveRepresentative, datum_positiveRepresentative] at hh
  exact Subtype.ext hh

/-- Normalize the central sign of any genuine mixed cusp datum. -/
def ofData (r : Data u v) : MixedPositiveRow u v :=
  ⟨positiveRepresentative (r.c, r.d), by
    refine ⟨?_, positive_positiveRepresentative (mixedRow_coprime r)⟩
    dsimp only [positiveRepresentative]
    split_ifs
    · exact r.mixedRow_isCoprime
    · simpa only [mul_neg] using r.mixedRow_isCoprime.neg_neg⟩

lemma ofData_positiveRepresentative (r : Data u v) :
    positiveRepresentative ((ofData r).datum.c, (ofData r).datum.d) = positiveRepresentative (r.c, r.d) :=
  datum_positiveRepresentative (ofData r)

lemma ofData_coset (w r : Data u v) (hu : 0 < u) (hv : 0 < v) :
    coset w (ofData r) = mkCoset ⟨Data.relativeElement w r, Data.relativeElement_mem_Gamma0 w r⟩ := by
  apply Quotient.sound
  change cosetRow (Data.relativeElement w (ofData r).datum) = cosetRow (Data.relativeElement w r)
  rw [relativeElement_cosetRow_iff w _ _ hu hv]
  exact ofData_positiveRepresentative r

lemma realEmbedding_injective : Function.Injective CuspNormalizer.realEmbedding := by
  intro g h he
  apply Subtype.ext
  ext i j
  have hh := congrArg (fun A : SL(2, ℝ) => A i j) he
  change (g i j : ℝ) = (h i j : ℝ) at hh
  exact_mod_cast hh

lemma coset_surjective (w : Data u v) (hu : 0 < u) (hv : 0 < v) : Function.Surjective (coset w) := by
  intro q
  induction q using Quotient.inductionOn with | h γ =>
    obtain ⟨r, hr⟩ := w.exists_mixedCoordinates hu γ.val γ.property
    refine ⟨ofData r, ?_⟩
    rw [ofData_coset w r hu hv]
    have he : Data.relativeElement w r = γ.val := by
      apply realEmbedding_injective
      apply mul_right_cancel (b := w.element hu)
      exact (w.realEmbedding_relativeElement_mul r hu).trans hr.symm
    apply Quotient.sound
    change cosetRow (Data.relativeElement w r) = cosetRow γ.val
    rw [he]

/-- Exact positive-row reindexing of the actual mixed cusp Poincaré series. -/
def equiv (w : Data u v) (hu : 0 < u) (hv : 0 < v) : MixedPositiveRow u v ≃ CuspCoset (u * v) :=
  Equiv.ofBijective (coset w) ⟨coset_injective w hu hv, coset_surjective w hu hv⟩

lemma term_coset (w : Data u v) (hu : 0 < u) (n : ℤ) (φ : ℝ → ℂ)
    (r : MixedPositiveRow u v) (z : UpperHalfPlane) :
    term n φ (coset w r) (w.element hu • z) = seed n φ (r.datum.element hu • z) := by
  change seed n φ (Data.relativeElement w r.datum • (w.element hu • z)) = _
  rw [← CuspNormalizer.realEmbedding_smul, ← mul_smul, Data.realEmbedding_relativeElement_mul]

lemma series_eq_tsum_mixedRows (w : Data u v) (hu : 0 < u) (hv : 0 < v)
    (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    series (u * v) n φ (w.element hu • z) =
      ∑' r : MixedPositiveRow u v, seed n φ (r.datum.element hu • z) := by
  unfold series
  rw [← (equiv w hu hv).tsum_eq (fun q => term n φ q (w.element hu • z))]
  congr 1
  funext r
  exact term_coset w hu n φ r z

end MixedPositiveRow

end
end Erdos287.MaassPoincare
