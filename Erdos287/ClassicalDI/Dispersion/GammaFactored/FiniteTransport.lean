import Erdos287.ClassicalDI.Dispersion.GammaFactored.Rectangle

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset Erdos287.PairPrimeMoment Erdos287.FactorableUpper

 theorem squarefree_convolution_pair_transport (f g : ArithmeticFunction ℂ)
    (Q Aux AllAux : Finset ℕ) (hAux : Aux ⊆ AllAux) (B : ℕ)
    (hQpos : ∀ q ∈ Q, 0 < q) (hQB : ∀ q ∈ Q, q ≤ B) (K : ℕ → ℕ → ℂ) :
    (∑ q ∈ Q, squarefreeArithmeticFactor (f * g) q * ∑ a ∈ Aux, K q a) =
      ∑ r ∈ Icc 1 B, ∑ s ∈ Icc 1 B, (if r.Coprime s then (1 : ℂ) else 0) *
        (squarefreeArithmeticFactor g s * ∑ a ∈ AllAux,
          if (r * s, a) ∈ Q ×ˢ Aux then squarefreeArithmeticFactor f r * K (r * s) a else 0) := by
  classical
  have hsf : (∑ q ∈ Q, squarefreeArithmeticFactor (f * g) q * ∑ a ∈ Aux, K q a) =
      weightedRemainder (Q.filter Squarefree) (fun q => ∑ a ∈ Aux, K q a) (f * g) := by
    unfold weightedRemainder
    rw [sum_filter]
    apply sum_congr rfl
    intro q hq
    rw [squarefreeArithmeticFactor_apply]
    split_ifs <;> simp only [zero_mul]
  rw [hsf, weightedRemainder_squarefree_convolution, productPairDomain_eq_rectangle hQpos hQB,
    sum_filter, sum_product]
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  by_cases hp : r * s ∈ Q
  · simp only [hp, ite_true, mem_product, true_and]
    by_cases hc : r.Coprime s
    · rw [ite_eq_left hc, ite_eq_left hc, one_mul, sum_indicator_subset AllAux Aux hAux, ← mul_sum]
      ring
    · simp only [hc, ite_false, zero_mul]
  · simp only [hp, ite_false, mem_product, false_and, sum_const_zero, mul_zero]

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
