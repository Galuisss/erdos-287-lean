import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.Normalizer
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Unit

namespace Erdos287.PairPrimeMoment

noncomputable section

open scoped Classical

theorem reciprocalPhase_square_shared_modulus (q : ℕ) [NeZero q] (a b : ℤ)
    (x : ZMod q) (m n : ℕ) :
    Kloosterman.reciprocalPhase q a (x * (m : ZMod q)) *
        star (Kloosterman.reciprocalPhase q b (x * (n : ZMod q))) =
      Kloosterman.reciprocalPhase q (a * n - b * m) (x * (m : ZMod q) * (n : ZMod q)) := by
  have hunit : IsUnit (x * (m : ZMod q) * (n : ZMod q)) ↔
      IsUnit (x * (m : ZMod q)) ∧ IsUnit (x * (n : ZMod q)) := by
    simp only [IsUnit.mul_iff]
    tauto
  by_cases hmn : IsUnit (x * (m : ZMod q)) ∧ IsUnit (x * (n : ZMod q))
  · have hx := (IsUnit.mul_iff.mp hmn.1).1
    have hm := (IsUnit.mul_iff.mp hmn.1).2
    have hn := (IsUnit.mul_iff.mp hmn.2).2
    have htot := hunit.mpr hmn
    simp only [Kloosterman.reciprocalPhase, ite_eq_left hmn.1, ite_eq_left hmn.2, ite_eq_left htot]
    rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    rw [zmod_product_inv_of_units q (x * (m : ZMod q)) (n : ZMod q) hmn.1 hn,
      zmod_product_inv_of_units q x (m : ZMod q) hx hm,
      zmod_product_inv_of_units q x (n : ZMod q) hx hn]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    calc
      _ = (a : ZMod q) * (x⁻¹ * (m : ZMod q)⁻¹) * ((n : ZMod q) * (n : ZMod q)⁻¹) -
          (b : ZMod q) * (x⁻¹ * (n : ZMod q)⁻¹) * ((m : ZMod q) * (m : ZMod q)⁻¹) := by
        rw [ZMod.mul_inv_of_unit _ hn, ZMod.mul_inv_of_unit _ hm]
        ring
      _ = _ := by ring
  · have htot : ¬IsUnit (x * (m : ZMod q) * (n : ZMod q)) := mt hunit.mp hmn
    unfold Kloosterman.reciprocalPhase
    rw [ite_eq_right htot]
    by_cases hm : IsUnit (x * (m : ZMod q))
    · have hn : ¬IsUnit (x * (n : ZMod q)) := fun hn ↦ hmn ⟨hm, hn⟩
      rw [ite_eq_right hn, star_zero, mul_zero]
    · rw [ite_eq_right hm, zero_mul]

theorem sharedWF_reciprocal_square_eq_secondNativeKernel (c v : ℕ+) (u r m n : ℕ)
    (A : ℤ) (h k : ℤ) :
    Kloosterman.reciprocalPhase (DIPoisson.cellModulus v c) (A * h)
        (((u * r : ℕ) : ZMod (DIPoisson.cellModulus v c)) * (m : ZMod (DIPoisson.cellModulus v c))) *
      star (Kloosterman.reciprocalPhase (DIPoisson.cellModulus v c) (A * k)
        (((u * r : ℕ) : ZMod (DIPoisson.cellModulus v c)) * (n : ZMod (DIPoisson.cellModulus v c)))) =
      typeISecondNativeKernel c v (u * m * n) (A * (h * n - k * m)) r := by
  rw [reciprocalPhase_square_shared_modulus]
  have he : A * h * n - A * k * m = A * (h * n - k * m) := by ring
  rw [he]
  unfold typeISecondNativeKernel
  congr 1
  push_cast
  ring

end

end Erdos287.PairPrimeMoment
