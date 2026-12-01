import Erdos287.RootDistributionReduction.GammaDispersion.Residues
import Erdos287.RootDistributionReduction.PrefixZeroMode.MaskExpansion

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap FourierTransform ArithmeticFunction.Moebius

attribute [local instance] lcmNeZero

theorem productResidueMean_moebius (q n u : ℕ) [NeZero q] :
    productResidueMean q n u = (q.totient : ℂ)⁻¹ * (if n.Coprime q then 1 else 0) *
      ∑ d ∈ q.divisors, if d ∣ u then (μ d : ℂ) else 0 := by
  rw [← coprime_indicator_moebius (NeZero.ne q) u]
  unfold productResidueMean
  have he : IsUnit ((u : ZMod q) * (n : ZMod q)) ↔ u.Coprime q ∧ n.Coprime q := by
    rw [← Nat.cast_mul, ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_left]
  simp_rw [he]
  split_ifs <;> simp_all

def mixedDivisorResidue (q₁ q₂ c₁ m d : ℕ) (z : ZMod (Nat.lcm q₁ q₂)) : ℂ :=
  if d ∣ z.val then productResidueCount q₁ c₁ m z.val else 0

theorem pairMixedResidue_moebius (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (z : ZMod (Nat.lcm q₁ q₂)) :
    pairDispersionResidue (true, false) q₁ q₂ c₁ c₂ m n z =
      (q₂.totient : ℂ)⁻¹ * (if n.Coprime q₂ then 1 else 0) *
        ∑ d ∈ q₂.divisors, (μ d : ℂ) * mixedDivisorResidue q₁ q₂ c₁ m d z := by
  dsimp only [pairDispersionResidue]
  simp only [Bool.false_eq_true, ite_true, ite_false]
  have hstar : star (productResidueMean q₂ n z.val) = productResidueMean q₂ n z.val := by
    unfold productResidueMean
    split_ifs <;> simp
  rw [hstar, productResidueMean_moebius]
  simp only [mul_sum]
  apply sum_congr rfl
  intro d hd
  unfold mixedDivisorResidue
  split_ifs <;> ring

def mixedDivisorFrequency (ψ : 𝓢(ℝ, ℂ)) (q₁ q₂ c₁ m d : ℕ) [NeZero q₁] [NeZero q₂] (h : ℤ) : ℂ :=
  periodicSchwartzFrequency ψ (Nat.lcm q₁ q₂) (mixedDivisorResidue q₁ q₂ c₁ m d) h

theorem pairMixedFrequency_moebius (ψ : 𝓢(ℝ, ℂ))
    (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂] (h : ℤ) :
    pairDispersionFrequency (true, false) ψ q₁ q₂ c₁ c₂ m n h =
      (q₂.totient : ℂ)⁻¹ * (if n.Coprime q₂ then 1 else 0) *
        ∑ d ∈ q₂.divisors, (μ d : ℂ) * mixedDivisorFrequency ψ q₁ q₂ c₁ m d h := by
  unfold pairDispersionFrequency mixedDivisorFrequency periodicSchwartzFrequency
  simp_rw [pairMixedResidue_moebius]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro z hz
  ring

end

end Erdos287.PairPrimeMoment
