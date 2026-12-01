import Erdos287.BombieriVinogradov.Assembly
import Erdos287.MangoldtPerron

/-! Explicit Bombieri--Vinogradov below the square-root level. -/

namespace Erdos287.BombieriVinogradov

open _root_.BombieriVinogradov.VaughanMeanValue

theorem character_prime_estimate : CharacterPrimeEstimate := by
  intro Y hY q _hq hq χ
  simpa only [psiCharacterSum, mul_comm] using
    MangoldtPerron.mangoldt_partialSum_bound χ hY hq

/-- B1: the sum of actual reduced-class prime errors at level `X^(1/2-d)`. -/
theorem sub_square_root_mean {X d : ℝ} (hX : Real.exp 256 ≤ X)
    (hd : 0 < d) (hd' : d ≤ 1 / 1000)
    (Q : ℕ) (hQ : (Q : ℝ) ≤ X ^ (1 / 2 - d)) :
    meanProgressionDiscrepancy X Q ≤
      10000000000000 * (1 + Real.log X) ^ 8 * X ^ (1 - d) :=
  sub_square_root_mean_of_character_estimate character_prime_estimate hX hd hd' Q hQ

end Erdos287.BombieriVinogradov

namespace Erdos287

open _root_.BombieriVinogradov.WeightedBombieriVinogradov

/-- Explicit finite-sum form of the sub-square-root Bombieri--Vinogradov estimate. -/
theorem bombieri_vinogradov_sub_square_root {X d : ℝ} (hX : Real.exp 256 ≤ X)
    (hd : 0 < d) (hd' : d ≤ 1 / 1000)
    (Q : ℕ) (hQ : (Q : ℝ) ≤ X ^ (1 / 2 - d)) :
    (∑ q ∈ Finset.Icc 1 Q, ⨆ a : (ZMod q)ˣ,
      |psiProgression ⌊X⌋₊ q (a : ZMod q) - X / (q.totient : ℝ)|) ≤
      10000000000000 * (1 + Real.log X) ^ 8 * X ^ (1 - d) :=
  BombieriVinogradov.sub_square_root_mean hX hd hd' Q hQ

end Erdos287
