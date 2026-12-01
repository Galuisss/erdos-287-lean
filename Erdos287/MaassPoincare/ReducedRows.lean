module

public import Erdos287.MaassPoincare.Translation

@[expose] public section

namespace Erdos287.MaassPoincare

open CuspMultiplicity

/-- Reduction of the actual bottom-right integer entry modulo the bottom-left entry. -/
def reduceRow {N : ℕ} (r : PrimitiveRow N) : PrimitiveRow N :=
  ⟨(r.val.1, r.val.2 % r.val.1), by
    refine ⟨?_, ?_, r.property.2.2⟩
    · obtain ⟨a, b, hab⟩ := r.property.1
      refine ⟨a + b * (r.val.2 / r.val.1), b, ?_⟩
      have hh := Int.emod_add_mul_ediv r.val.2 r.val.1
      linear_combination hab + b * hh
    · rcases r.property.2.1 with hc | ⟨hc, hd⟩
      · exact Or.inl hc
      · exact Or.inr ⟨hc, by simpa only [hc, Int.emod_zero] using hd⟩⟩

lemma reduceRow_bounds {N : ℕ} {r : PrimitiveRow N} (hc : 0 < r.val.1) :
    0 ≤ (reduceRow r).val.2 ∧ (reduceRow r).val.2 < r.val.1 :=
  ⟨Int.emod_nonneg _ hc.ne', Int.emod_lt_of_pos _ hc⟩

/-- The exact decomposition `d = d₀ + ck` of every arithmetic cusp row. -/
lemma shift_reduceRow {N : ℕ} (r : PrimitiveRow N) :
    shiftRow (reduceRow r) (r.val.2 / r.val.1) = r := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact Int.emod_add_mul_ediv r.val.2 r.val.1

/-- The integer translation parameter is unique for every nondiagonal bottom row. -/
lemma shiftRow_injective {N : ℕ} {r : PrimitiveRow N} (hc : 0 < r.val.1) :
    Function.Injective (shiftRow r) := by
  intro k l he
  have hh := congrArg (fun t : PrimitiveRow N => t.val.2) he
  change r.val.2 + r.val.1 * k = r.val.2 + r.val.1 * l at hh
  exact mul_left_cancel₀ hc.ne' (add_left_cancel hh)

end Erdos287.MaassPoincare
