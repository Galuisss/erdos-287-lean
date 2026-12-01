import Mathlib.Analysis.Complex.Basic

namespace Erdos287.PairPrimeMoment

open scoped Classical

theorem finite_unit_compatibility_gate_reduce (own base compat fixedCompat : Prop)
    [Decidable own] [Decidable base] [Decidable compat] [Decidable fixedCompat] (phase : ℂ)
    (hunit : (if own then phase else 0) = if base then phase else 0)
    (hcompat : own → (compat ↔ fixedCompat)) :
    (if own then if compat then phase else 0 else 0) =
    if base ∧ fixedCompat then phase else 0 := by
  by_cases hf : fixedCompat
  · by_cases ho : own
    · have hc := (hcompat ho).mpr hf
      simpa only [ite_eq_left ho, ite_eq_left hc, hf, and_true] using hunit
    · simpa only [ite_eq_right ho, hf, and_true] using hunit
  · by_cases ho : own
    · have hc : ¬compat := fun h ↦ hf ((hcompat ho).mp h)
      simp only [ite_eq_left ho, ite_eq_right hc, hf, and_false, ite_false]
    · simp only [ite_eq_right ho, hf, and_false, ite_false]

end Erdos287.PairPrimeMoment
