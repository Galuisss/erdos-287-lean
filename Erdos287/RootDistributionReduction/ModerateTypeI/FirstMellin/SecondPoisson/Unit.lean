import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.Square
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.CoprimeGeometry
import Erdos287.DIPoisson.Block

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

theorem reciprocalPhase_mul_unit {q : ℕ} [NeZero q] (u : (ZMod q)ˣ)
    (w : ℤ) (n : ZMod q) :
    Kloosterman.reciprocalPhase q w ((u : ZMod q) * n) =
      Kloosterman.reciprocalPhase q
        (((w : ZMod q) * (u : ZMod q)⁻¹).val : ℤ) n := by
  classical
  by_cases hn : IsUnit n
  · rcases hn with ⟨t, rfl⟩
    have hut : IsUnit ((u : ZMod q) * (t : ZMod q)) := u.isUnit.mul t.isUnit
    have hi : ((u : ZMod q) * (t : ZMod q))⁻¹ =
        (↑t⁻¹ : ZMod q) * (↑u⁻¹ : ZMod q) := by
      rw [← Units.val_mul, ZMod.inv_coe_unit, mul_inv_rev, Units.val_mul]
    simp only [Kloosterman.reciprocalPhase, ite_eq_left hut, ite_eq_left t.isUnit,
      Int.cast_natCast, ZMod.natCast_zmod_val, hi, ZMod.inv_coe_unit]
    congr 1
    ring
  · have hun : ¬ IsUnit ((u : ZMod q) * n) := by
      intro h
      exact hn (isUnit_of_mul_isUnit_right h)
    simp only [Kloosterman.reciprocalPhase, ite_eq_right hn, ite_eq_right hun]

/-- The integer extension of the exact kernel obtained by squaring the first Mellin row. -/
def typeISecondNativeKernel (c v : ℕ+) (u : ℕ) (w n : ℤ) : ℂ :=
  Kloosterman.reciprocalPhase (DIPoisson.cellModulus v c) w
    ((u : ZMod (DIPoisson.cellModulus v c)) * (n : ZMod (DIPoisson.cellModulus v c)))

theorem typeISecondNativeKernel_nat (c v : ℕ+) (u n : ℕ) (w : ℤ) :
    typeISecondNativeKernel c v u w n = typeIFirstNativeKernel c (u * n) v w := by
  have hq : 0 < (v : ℕ) * (c : ℕ) := Nat.mul_pos v.pos c.pos
  simp only [typeISecondNativeKernel, typeIFirstNativeKernel, dite_eq_left hq,
    Int.cast_natCast, Nat.cast_mul]
  rfl

theorem typeISecondNativeKernel_unit (c v : ℕ+) (u : ℕ)
    (hu : u.Coprime (DIPoisson.cellModulus v c)) (w n : ℤ) :
    typeISecondNativeKernel c v u w n =
      Kloosterman.reciprocalPhase (DIPoisson.cellModulus v c)
        (((w : ZMod (DIPoisson.cellModulus v c)) *
          (u : ZMod (DIPoisson.cellModulus v c))⁻¹).val : ℤ)
        (n : ZMod (DIPoisson.cellModulus v c)) := by
  simpa only [typeISecondNativeKernel, ZMod.coe_unitOfCoprime] using
    reciprocalPhase_mul_unit (ZMod.unitOfCoprime u hu) w
      (n : ZMod (DIPoisson.cellModulus v c))

theorem typeISecondNativeKernel_poisson (ψ : 𝓢(ℝ, ℂ)) (c v : ℕ+) (u : ℕ)
    (hu : u.Coprime (DIPoisson.cellModulus v c)) (w : ℤ) :
    (∑' n : ℤ, typeISecondNativeKernel c v u w n * ψ n) =
      (DIPoisson.cellModulus v c : ℝ)⁻¹ • ∑' h : ℤ,
        (𝓕 ψ) ((h : ℝ) / (DIPoisson.cellModulus v c : ℝ)) *
          Kloosterman.sum (DIPoisson.cellModulus v c)
            (h : ZMod (DIPoisson.cellModulus v c))
            ((w : ZMod (DIPoisson.cellModulus v c)) *
              (u : ZMod (DIPoisson.cellModulus v c))⁻¹) := by
  simp_rw [typeISecondNativeKernel_unit c v u hu]
  simpa only [DIPoisson.reciprocalCount, Int.cast_natCast, ZMod.natCast_zmod_val] using
    DIPoisson.reciprocalCount_poisson (q := DIPoisson.cellModulus v c) ψ
      (((w : ZMod (DIPoisson.cellModulus v c)) *
        (u : ZMod (DIPoisson.cellModulus v c))⁻¹).val : ℤ)

theorem typeISecondNativeKernel_summable (ψ : 𝓢(ℝ, ℂ)) (c v : ℕ+) (u : ℕ)
    (hu : u.Coprime (DIPoisson.cellModulus v c)) (w : ℤ) :
    Summable (fun n : ℤ ↦ ‖typeISecondNativeKernel c v u w n * ψ n‖) := by
  simp_rw [typeISecondNativeKernel_unit c v u hu]
  exact DIPoisson.summable_norm_reciprocalCount ψ _

end

end Erdos287.PairPrimeMoment
