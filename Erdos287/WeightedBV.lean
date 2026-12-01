import Erdos287.WeightedBV.Multiplicities

/-! Explicit divisor-weighted B1 and its common-start power saving. -/

namespace Erdos287

open _root_.BombieriVinogradov.WeightedBombieriVinogradov

/-- The actual divisor-weighted progression mean with a fully explicit logarithmic loss. -/
theorem bombieri_vinogradov_divisor_weighted (h : ℕ) {X d : ℝ}
    (hX : Real.exp 256 ≤ X) (hd : 0 < d) (hd' : d ≤ 1 / 1000)
    (Q : ℕ) (hQ : (Q : ℝ) ≤ X ^ (1 / 2 - d)) :
    (∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) ^ h *
      ⨆ a : (ZMod q)ˣ, |psiProgression ⌊X⌋₊ q (a : ZMod q) - X / (q.totient : ℝ)|) ≤
        10000000 * (1 + Real.log X) ^ (5 + 2 ^ (2 * h)) * X ^ (1 - d / 2) :=
  WeightedBV.divisorWeightedMean_explicit h hX hd hd' Q hQ

/-- All divisor weights needed by the 26-group modulus multiplicities fit the common threshold. -/
theorem bombieri_vinogradov_divisor_weighted_M26 {h : ℕ}
    (hh : h ≤ 3000000000000000000) {X d : ℝ}
    (hX : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ X)
    (hd : WeightedBV.bvMargin ≤ d) (hd' : d ≤ 1 / 1000)
    (Q : ℕ) (hQ : (Q : ℝ) ≤ X ^ (1 / 2 - d)) :
    (∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) ^ h *
      ⨆ a : (ZMod q)ˣ, |psiProgression ⌊X⌋₊ q (a : ZMod q) - X / (q.totient : ℝ)|) ≤
        X ^ (1 - d / 4) :=
  WeightedBV.divisorWeightedMean_M26 hh hX hd hd' Q hQ

end Erdos287
