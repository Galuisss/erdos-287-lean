import Erdos287.ClassicalDI.TypeI.Gram.NativeActual
import Erdos287.ClassicalDI.TypeI.Auxiliary

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open Finset Set MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def actualSignedGammaSquare {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (auxBlock : ℕ)
    (f : ArithmeticFunction ℂ) (d : ℕ) (ε : ℤ) (M twist : ℝ) (R H Cb Ns : Finset ℕ) : ℝ :=
  ∑ a : ActualAux A e N hN auxBlock,
    actualSignedBlockNorm A e N hN f d a.val ε M twist R H Cb Ns ^ 2

theorem actualSignedGammaSquare_native_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x θ ξ ρ m : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (h : Payment.TypeIRegion θ ξ ρ m) (hm : m ≤ θ + ξ + 1 / 100)
    (auxBlock : ℕ)
    (g : ActualAux A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock →
      FixedScales x θ ξ ρ m)
    (hD : ∀ a, 1 ≤ (g a).D) (hC : ∀ a, 1 ≤ (g a).C) (hW : ∀ a, 1 ≤ (g a).Wcap)
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (d R₀ H₀ : ℕ) (hd : 0 < d) (hH₀ : 0 < H₀)
    (hFR : ∀ a : ActualAux A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock,
      firstFixedModulus A e a.val ≤ R₀)
    (hFH : ∀ a : ActualAux A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock,
      firstFixedModulus A e a.val * H₀ ≤ R₀)
    (ε : ℤ) (hε : actualGramFrequency A e ε ≠ 0) (M twist : ℝ) (hM : 0 ≤ M)
    (R H Cb Ns : Finset ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hCb : ∀ a, ∀ c ∈ Cb, (g a).C ≤ c ∧ (c : ℝ) ≤ 2 * (g a).C)
    (hNs : ∀ a, ∀ v ∈ Ns, (g a).D ≤ v ∧ (v : ℝ) ≤ 2 * (g a).D)
    (hRphys : ∀ a, (g a).R = (d : ℝ) * R₀)
    (hWphys : ∀ a, (g a).Wcap = 4 * ((actualGramFrequency A e ε).natAbs : ℝ) * R₀ * H₀)
    (hu : ∀ a, actualGramUnit A e a.val ∈ typeISecondWindowPNats (g a).U)
    (hscale : ((d ^ 2 * (2 * R₀) * (2 * R₀) : ℕ) : ℝ) ≤ x ^ (3 : ℕ))
    (hrow : ∀ r ∈ R, 0 < r ∧ ((d * r : ℕ) : ℝ) ≤ x ^ (3 : ℕ))
    (hHpos : ∀ h ∈ H, 0 < h) (hprod : ∀ r ∈ R, ∀ h ∈ H, ((r * h : ℕ) : ℝ) ≤ x ^ (3 : ℕ)) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    actualSignedGammaSquare A e N hN1 auxBlock f d ε M twist R H Cb Ns ≤
      ∑ a : ActualAux A e N hN1 auxBlock,
        (M / ((d : ℝ) ^ 2 * R₀ * (g a).C)) ^ 2 * N ^ DITail.omega *
          actualFirstRootMass A e N hN1 a.val a.coprime *
          (∫ ζ : ℝ, ‖typeIFirstMellinDensity DICutoff.order twist
            ((ε : ℝ) * M * H₀ / ((firstFixedModulus A e a.val : ℝ) * d ^ 2 * R₀ * (g a).C)) ζ‖) ^ 2 *
          nativeGramCost (g a) R₀ H₀ (nativeModulusIndex d R₀)
            (nativeDeterminantIndex (actualGramFrequency A e ε) R₀ H₀) := by
  classical
  intro hN1
  apply sum_le_sum
  intro a _
  exact actualSignedBlockNorm_native_sq_M0 A e hN hx h hm (g a) (hD a) (hC a) (hW a)
    a.val a.squarefree a.coprime a.length_bound f hf d R₀ H₀ hd hH₀ (hFR a) (hFH a)
    ε hε M twist hM R H Cb Ns hR hH (hCb a) (hNs a) (hRphys a) (hWphys a) (hu a)
    hscale hrow hHpos hprod

end

end Erdos287.ClassicalDI.TypeI.Gram
