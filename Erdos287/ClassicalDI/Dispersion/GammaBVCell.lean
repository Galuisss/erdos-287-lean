import Erdos287.ClassicalDI.Dispersion.GammaCell
import Erdos287.ClassicalDI.Dispersion.UnitBlock
import Erdos287.ClassicalDI.Dispersion.GammaModulus
import Erdos287.ClassicalDI.Dispersion.GammaBVWindow

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

set_option linter.constructorNameAsVariable false

theorem gammaDyadicUnitPrefix_window_eq_cell {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (σ₀ : ℝ)
    (auxBlock mainBlock block X Y : ℕ) :
    gammaDyadicUnitPrefix A e N hN f auxBlock mainBlock (hbWindowLower X block) (hbWindowUpper Y block) =
      gammaCellFour A e N hN f σ₀ auxBlock mainBlock block X Y := by
  classical
  let Q := dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock
  let T := dyadicSlice (largeGammaCarrier N) mainBlock
  let P := Q ×ˢ T
  let F : ℕ → (ℕ × ℕ) → ℂ := fun j p =>
    ∑ box ∈ activeFactorBoxes (Ioc X Y) block j,
      actualUnitRootHBBox A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
        f p.2 p.1 σ₀ block j box X Y
  have he : gammaDyadicUnitPrefix A e N hN f auxBlock mainBlock
      (hbWindowLower X block) (hbWindowUpper Y block) =
      ∑ p ∈ P, (1 : ℂ) * (4 * F 1 p - 6 * F 2 p + 4 * F 3 p - F 4 p) := by
    unfold gammaDyadicUnitPrefix
    simp only [mul_sum, P, sum_product, one_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro aux haux
    apply sum_congr rfl
    intro q hq
    exact actualCanonicalUnitRootWindow_HB_block A e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f q aux σ₀ X Y block
  rw [he, sum_weighted_four]
  have hj (j : ℕ) : (∑ p ∈ P, (1 : ℂ) * F j p) =
      ∑ box ∈ activeFactorBoxes (Ioc X Y) block j,
        gammaDyadicUnitHBBox A e N hN f σ₀ auxBlock mainBlock block j box X Y := by
    rw [show (∑ p ∈ P, (1 : ℂ) * F j p) =
        ∑ box ∈ activeFactorBoxes (Ioc X Y) block j, ∑ p ∈ P,
          (1 : ℂ) * actualUnitRootHBBox A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
            f p.2 p.1 σ₀ block j box X Y from sum_weighted_sum_exchange P _ (fun _ => 1) _]
    apply sum_congr rfl
    intro box hbox
    simp only [one_mul, P, sum_product, Q, T, gammaDyadicUnitHBBox]
  rw [hj 1, hj 2, hj 3, hj 4]
  rfl

theorem gammaCellFour_BV_saving {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18)) (f : ArithmeticFunction ℂ)
    (hH : H + 2 ≤ 3000000000000000000) (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ H)
    (σ₀ : ℝ) (auxBlock mainBlock block X Y : ℕ) (hNX : N ≤ X)
    (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) (hb : block ∈ dyadicSlices (Ioc X Y))
    (hnot : ¬Block (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) :
    ‖gammaCellFour A e N hN f σ₀ auxBlock mainBlock block X Y‖ ≤
      N ^ (1 - typeISmoothingExponent / 2) := by
  classical
  have hpdata (p : ℕ × ℕ) (hp : p ∈ gammaDyadicPairCarrier e N hN auxBlock mainBlock) :
      0 < p.1 ∧ 0 < p.2 ∧ (canonicalPrimeModulus A e p : ℝ) ≤ N ^ (1 / 2 - τ / 4) := by
    have hp' := mem_product.mp hp
    have hq := largeGammaCarrier_bounds (Threshold.pos_of_quarter_le hN) (mem_filter.mp hp'.1).1
    have ha := retainedLabelCarrier_actual_bounds e
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) (mem_filter.mp hp'.2).1
    exact ⟨hq.1, ha.1, non_spectral_cell_moduli_le A e hD hN hNx hxN hnot p hp⟩
  have hwindow : hbWindowLower X block ≤ hbWindowUpper Y block := by
    obtain ⟨m, hm, hidx⟩ := mem_image.mp hb
    exact hbWindow_nonempty_bounds (mem_filter.mpr ⟨hm, hidx⟩)
  have hNX' : N ≤ (hbWindowLower X block : ℝ) :=
    hNX.trans (by exact_mod_cast (le_max_left X (2 ^ block - 1)))
  have hYN' : (hbWindowUpper Y block : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
    (show (hbWindowUpper Y block : ℝ) ≤ (Y : ℝ) by
      exact_mod_cast (min_le_left Y (2 ^ (block + 1) - 1))).trans hYN
  have hh := gammaBV_unit_window_saving A e hN (squarefreeArithmeticFactor f) hH
    (fun q => (squarefreeArithmeticFactor_norm f q).trans (hf q))
    (gammaDyadicPairCarrier e N hN auxBlock mainBlock) hpdata
    (hbWindowLower X block) (hbWindowUpper Y block) hNX' hwindow hYN'
  rw [← gammaDyadicUnitPrefix_window_eq_cell A e N hN f σ₀ auxBlock mainBlock block X Y]
  simpa only [gammaDyadicUnitPrefix, gammaDyadicPairCarrier, sum_product, mul_sum] using hh

end
end Erdos287.ClassicalDI.Dispersion
