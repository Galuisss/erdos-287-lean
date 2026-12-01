module

public import Erdos287.MaassPoincare.MixedCuspCosets

/-! Unique modulus, unit residue and integer-translate coordinates for the mixed cusp rows. -/

@[expose] public section

namespace Erdos287.MaassPoincare

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CuspNormalizer CuspMultiplicity

/-- The actual mixed modulus has `v*c>0` and `u` invertible modulo `v*c`. -/
def MixedModulus (u v : ℕ) :=
  {c : ℕ // 0 < v * c ∧ IsCoprime (u : ℤ) ((v * c : ℕ) : ℤ)}

instance {u v : ℕ} (q : MixedModulus u v) : NeZero (v * q.val) := ⟨q.property.1.ne'⟩

abbrev MixedRowParameters (u v : ℕ) := Σ q : MixedModulus u v, (ZMod (v * q.val))ˣ × ℤ

abbrev MixedNondiagonalRow (u v : ℕ) := {r : MixedPositiveRow u v // 0 < r.val.1}

def mixedParameterRow {u v : ℕ} (p : MixedRowParameters u v) : MixedPositiveRow u v :=
  let r := ((mixedRowOfUnit u v p.1.val p.1.property.2 p.2.1).datum).rightShift p.2.2
  ⟨(r.c, r.d), r.mixedRow_isCoprime, Or.inl (by
    change 0 < (p.1.val : ℤ)
    have hh := p.1.property.1
    exact_mod_cast (pos_of_mul_pos_right hh (Nat.zero_le v)))⟩

lemma mixedParameterRow_first {u v : ℕ} (p : MixedRowParameters u v) :
    (mixedParameterRow p).val.1 = (p.1.val : ℤ) := rfl

lemma mixedParameterRow_second {u v : ℕ} (p : MixedRowParameters u v) :
    (mixedParameterRow p).val.2 = (((p.2.1 : ZMod (v * p.1.val)).val : ℕ) : ℤ) +
      ((v * p.1.val : ℕ) : ℤ) * p.2.2 := by
  change _ + (v : ℤ) * (p.1.val : ℤ) * p.2.2 = _
  rw [Nat.cast_mul]
  rfl

lemma mixedParameterRow_positive {u v : ℕ} (p : MixedRowParameters u v) :
    0 < (mixedParameterRow p).val.1 := by
  rw [mixedParameterRow_first]
  have hh := p.1.property.1
  exact_mod_cast (pos_of_mul_pos_right hh (Nat.zero_le v))

lemma mixedParameterRow_injective {u v : ℕ} : Function.Injective (mixedParameterRow (u := u) (v := v)) := by
  rintro ⟨q, d, k⟩ ⟨r, e, l⟩ he
  have hc := congrArg (fun t : MixedPositiveRow u v => t.val.1) he
  simp only [mixedParameterRow_first] at hc
  have hqr : q = r := by apply Subtype.ext; exact_mod_cast hc
  cases hqr
  have hd := congrArg (fun t : MixedPositiveRow u v => t.val.2) he
  simp only [mixedParameterRow_second] at hd
  have hres := congrArg (fun z : ℤ => (z : ZMod (v * q.val))) hd
  push_cast at hres
  have hzero : (v : ZMod (v * q.val)) * (q.val : ZMod (v * q.val)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  simp only [hzero, zero_mul, add_zero, ZMod.natCast_zmod_val] at hres
  have hde : d = e := Units.ext hres
  cases hde
  have hkl : k = l := mul_left_cancel₀ (by exact_mod_cast NeZero.ne (v * q.val)) (add_left_cancel hd)
  cases hkl
  rfl

lemma exists_mixed_parameters {u v : ℕ} (hv : 0 < v) (r : MixedNondiagonalRow u v) :
    ∃ p : MixedRowParameters u v, mixedParameterRow p = r.val := by
  let c := r.val.val.1.toNat
  have hc : (c : ℤ) = r.val.val.1 := Int.toNat_of_nonneg r.property.le
  have hcpos : 0 < c := by dsimp only [c]; omega
  have hcop : IsCoprime (u : ℤ) ((v * c : ℕ) : ℤ) := by
    have hh := r.val.property.1.of_mul_left_left
    simpa only [Nat.cast_mul, hc] using hh
  letI : NeZero (v * c) := ⟨(Nat.mul_pos hv hcpos).ne'⟩
  let q : MixedModulus u v := ⟨c, Nat.mul_pos hv hcpos, hcop⟩
  have hdcop : IsCoprime r.val.val.2 ((v * c : ℕ) : ℤ) := by
    have hh := r.val.property.1.of_mul_left_right
    simpa only [Nat.cast_mul, hc] using hh
  let d := ZMod.unitOfIsCoprime r.val.val.2 hdcop
  refine ⟨⟨q, d, r.val.val.2 / ((v * c : ℕ) : ℤ)⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact hc
  · rw [mixedParameterRow_second]
    change (((d : ZMod (v * c)).val : ℕ) : ℤ) +
      ((v * c : ℕ) : ℤ) * (r.val.val.2 / ((v * c : ℕ) : ℤ)) = r.val.val.2
    have hd : (d : ZMod (v * c)) = (r.val.val.2 : ZMod (v * c)) := rfl
    rw [hd, ZMod.val_intCast]
    exact Int.emod_add_mul_ediv _ _

def mixedRowDecompositionEquiv {u v : ℕ} (hv : 0 < v) :
    MixedRowParameters u v ≃ MixedNondiagonalRow u v :=
  Equiv.ofBijective (fun p => ⟨mixedParameterRow p, mixedParameterRow_positive p⟩)
    ⟨fun _ _ he => mixedParameterRow_injective (congrArg Subtype.val he), fun r => by
      obtain ⟨p, hp⟩ := exists_mixed_parameters hv r
      exact ⟨p, Subtype.ext hp⟩⟩

end
end Erdos287.MaassPoincare
