import Erdos287.DIPoisson.Truncation

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

 def typeIFirstSignedFrequency (negative : Bool) (h : ℕ) : ℤ :=
  if negative then -(h : ℤ) else h

 theorem finiteFrequencies_signed_sum {K : Type*} [AddCommMonoid K] (H : ℕ) (F : ℤ → K) :
    (∑ negative : Bool, ∑ h ∈ Icc 1 H, F (typeIFirstSignedFrequency negative h)) =
      ∑ h ∈ (DIPoisson.finiteFrequencies H).erase 0, F h := by
  classical
  rw [← sum_product' (univ : Finset Bool) (Icc 1 H)]
  apply sum_bij (fun p _ ↦ typeIFirstSignedFrequency p.1 p.2)
  · intro p hp
    have hh := mem_Icc.mp (mem_product.mp hp).2
    rcases p with ⟨b, h⟩
    cases b <;> simp only [typeIFirstSignedFrequency, Bool.false_eq_true, ↓reduceIte,
      DIPoisson.finiteFrequencies, mem_erase, mem_Icc] <;> omega
  · intro p hp q hq he
    have hp' := mem_Icc.mp (mem_product.mp hp).2
    have hq' := mem_Icc.mp (mem_product.mp hq).2
    rcases p with ⟨b, h⟩
    rcases q with ⟨b', h'⟩
    cases b <;> cases b' <;>
      simp only [typeIFirstSignedFrequency, Bool.false_eq_true, ↓reduceIte] at he <;>
      congr 1 <;> omega
  · intro h hh
    have hh' : h ≠ 0 ∧ -(H : ℤ) ≤ h ∧ h ≤ H := by
      simpa only [DIPoisson.finiteFrequencies, mem_erase, mem_Icc] using hh
    by_cases hpos : 0 < h
    · refine ⟨(false, h.toNat), mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ?_⟩, ?_⟩
      · omega
      · simp only [typeIFirstSignedFrequency, Bool.false_eq_true, ↓reduceIte]
        omega
    · refine ⟨(true, (-h).toNat), mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ?_⟩, ?_⟩
      · omega
      · simp only [typeIFirstSignedFrequency, ↓reduceIte]
        omega
  · intro p hp
    rfl

end

end Erdos287.PairPrimeMoment
