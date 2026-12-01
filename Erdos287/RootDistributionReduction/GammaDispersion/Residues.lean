import Erdos287.RootDistributionReduction.PrefixZeroMode.UnitSchwartzPoisson

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

def productResidueCount (q c n u : ℕ) : ℂ :=
  if (u : ZMod q) * (n : ZMod q) = (c : ZMod q) then 1 else 0

def productResidueMean (q n u : ℕ) : ℂ :=
  (q.totient : ℂ)⁻¹ * (if IsUnit ((u : ZMod q) * (n : ZMod q)) then 1 else 0)

theorem unitShortColumn_singleton_count_sub_mean (q c n u : ℕ) [NeZero q] :
    unitShortColumn {n} (fun _ ↦ 1) q c u = productResidueCount q c n u - productResidueMean q n u := by
  simp only [unitShortColumn, sum_singleton, one_mul, typeIResidueTest,
    productResidueCount, productResidueMean, Int.cast_natCast, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  split_ifs <;> simp only [Complex.ofReal_one, Complex.ofReal_zero]

/-- The two Boolean coordinates choose the actual progression or its unit mean. -/
def pairDispersionResidue (mode : Bool × Bool) (q₁ q₂ c₁ c₂ m n : ℕ)
    (z : ZMod (Nat.lcm q₁ q₂)) : ℂ :=
  (if mode.1 then productResidueCount q₁ c₁ m z.val else productResidueMean q₁ m z.val) *
    star (if mode.2 then productResidueCount q₂ c₂ n z.val else productResidueMean q₂ n z.val)

theorem unitPairResidueWeight_four_terms (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (z : ZMod (Nat.lcm q₁ q₂)) :
    unitPairResidueWeight q₁ q₂ c₁ c₂ {m} {n} (fun _ ↦ 1) (fun _ ↦ 1) z =
      pairDispersionResidue (true, true) q₁ q₂ c₁ c₂ m n z -
        pairDispersionResidue (true, false) q₁ q₂ c₁ c₂ m n z -
        pairDispersionResidue (false, true) q₁ q₂ c₁ c₂ m n z +
        pairDispersionResidue (false, false) q₁ q₂ c₁ c₂ m n z := by
  unfold unitPairResidueWeight pairDispersionResidue
  simp only [unitShortColumn_singleton_count_sub_mean, Bool.false_eq_true, ite_true, ite_false, star_sub]
  ring

def pairDispersionFrequency (mode : Bool × Bool) (ψ : 𝓢(ℝ, ℂ))
    (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂] (h : ℤ) : ℂ :=
  periodicSchwartzFrequency ψ (Nat.lcm q₁ q₂) (pairDispersionResidue mode q₁ q₂ c₁ c₂ m n) h

theorem pairDispersionFrequency_summable (mode : Bool × Bool) (ψ : 𝓢(ℝ, ℂ))
    (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂] :
    Summable (pairDispersionFrequency mode ψ q₁ q₂ c₁ c₂ m n) :=
  periodicSchwartzFrequency_summable ψ (Nat.lcm q₁ q₂) _

theorem unitDoubleSchwartzFrequency_four_terms (ψ : 𝓢(ℝ, ℂ))
    (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) (h : ℤ) :
    unitDoubleSchwartzFrequency ψ q₁ q₂ c₁ c₂ {m} {n} (fun _ ↦ 1) (fun _ ↦ 1) h =
      pairDispersionFrequency (true, true) ψ q₁ q₂ c₁ c₂ m n h -
        pairDispersionFrequency (true, false) ψ q₁ q₂ c₁ c₂ m n h -
        pairDispersionFrequency (false, true) ψ q₁ q₂ c₁ c₂ m n h +
        pairDispersionFrequency (false, false) ψ q₁ q₂ c₁ c₂ m n h := by
  rw [unitDoubleSchwartzFrequency_eq_periodic ψ q₁ q₂ c₁ c₂ hc₁ hc₂]
  unfold pairDispersionFrequency periodicSchwartzFrequency
  simp_rw [unitPairResidueWeight_four_terms]
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]

end

end Erdos287.PairPrimeMoment
