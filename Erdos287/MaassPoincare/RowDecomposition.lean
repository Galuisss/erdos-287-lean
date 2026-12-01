module

public import Erdos287.MaassPoincare.KloostermanPhase

@[expose] public section

namespace Erdos287.MaassPoincare

/-- The actual positive Kloosterman moduli allowed by the level condition. -/
def Modulus (N : ℕ) := {q : ℕ // 0 < q ∧ N ∣ q}

instance {N : ℕ} (q : Modulus N) : NeZero q.val := ⟨q.property.1.ne'⟩

/-- A positive modulus, a unit bottom-right residue, and its integer translation. -/
abbrev RowParameters (N : ℕ) := Σ q : Modulus N, (ZMod q.val)ˣ × ℤ

/-- Positive-bottom-left rows, with the identity cusp coset omitted. -/
abbrev PositivePrimitiveRow (N : ℕ) := {r : PrimitiveRow N // 0 < r.val.1}

def parameterRow {N : ℕ} (v : RowParameters N) : PrimitiveRow N :=
  shiftRow (rowOfUnit v.1.val v.1.property.2 v.2.1) v.2.2

@[simp] lemma parameterRow_first {N : ℕ} (v : RowParameters N) :
    (parameterRow v).val.1 = (v.1.val : ℤ) := rfl

@[simp] lemma parameterRow_second {N : ℕ} (v : RowParameters N) :
    (parameterRow v).val.2 = (((v.2.1 : ZMod v.1.val).val : ℕ) : ℤ) + (v.1.val : ℤ) * v.2.2 := rfl

lemma parameterRow_positive {N : ℕ} (v : RowParameters N) : 0 < (parameterRow v).val.1 := by
  rw [parameterRow_first]
  exact_mod_cast v.1.property.1

lemma parameterRow_injective {N : ℕ} : Function.Injective (parameterRow (N := N)) := by
  rintro ⟨q, u, k⟩ ⟨r, v, l⟩ he
  have hc := congrArg (fun t : PrimitiveRow N => t.val.1) he
  simp only [parameterRow_first] at hc
  have hqr : q = r := by
    apply Subtype.ext
    exact_mod_cast hc
  cases hqr
  have hd := congrArg (fun t : PrimitiveRow N => t.val.2) he
  simp only [parameterRow_second] at hd
  have hres := congrArg (fun z : ℤ => (z : ZMod q.val)) hd
  push_cast at hres
  simp only [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val] at hres
  have huv : u = v := Units.ext hres
  cases huv
  have hkl : k = l := mul_left_cancel₀ (by exact_mod_cast NeZero.ne q.val) (add_left_cancel hd)
  cases hkl
  rfl

lemma exists_parameters_of_positiveRow {N : ℕ} (r : PositivePrimitiveRow N) :
    ∃ v : RowParameters N, parameterRow v = r.val := by
  let qnat := r.val.val.1.toNat
  have hqcast : (qnat : ℤ) = r.val.val.1 := Int.toNat_of_nonneg r.property.le
  have hqpos : 0 < qnat := by dsimp [qnat]; omega
  have hN : N ∣ qnat := by
    have hh : (N : ℤ) ∣ (qnat : ℤ) := by rw [hqcast]; exact r.val.property.2.2
    exact_mod_cast hh
  let q : Modulus N := ⟨qnat, hqpos, hN⟩
  let : NeZero qnat := ⟨hqpos.ne'⟩
  have hcop : IsCoprime r.val.val.2 (qnat : ℤ) := by rw [hqcast]; exact r.val.property.1.symm
  let u : (ZMod qnat)ˣ := ZMod.unitOfIsCoprime r.val.val.2 hcop
  refine ⟨⟨q, u, r.val.val.2 / (qnat : ℤ)⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact hqcast
  · change (((u : ZMod qnat).val : ℕ) : ℤ) + (qnat : ℤ) * (r.val.val.2 / (qnat : ℤ)) = r.val.val.2
    have hu : (u : ZMod qnat) = (r.val.val.2 : ZMod qnat) := rfl
    rw [hu, ZMod.val_intCast]
    exact Int.emod_add_mul_ediv _ _

/-- Every actual nondiagonal cusp row occurs exactly once as `(q,unit residue,integer translate)`. -/
noncomputable def rowDecompositionEquiv (N : ℕ) : RowParameters N ≃ PositivePrimitiveRow N :=
  Equiv.ofBijective (fun v => ⟨parameterRow v, parameterRow_positive v⟩)
    ⟨fun _ _ he => parameterRow_injective (congrArg Subtype.val he), fun r => by
      obtain ⟨v, hv⟩ := exists_parameters_of_positiveRow r
      exact ⟨v, Subtype.ext hv⟩⟩

end Erdos287.MaassPoincare
