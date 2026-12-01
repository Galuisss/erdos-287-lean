import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.UniformFrequencyScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace Erdos287.PairPrimeMoment
noncomputable section
open Finset
open scoped Classical

theorem sharedShort_uniform_polynomial_caps {N Q V A : ℝ}
    (hN : 1 ≤ N) (hfixed : 8 ≤ N ^ (1 / 1000 : ℝ))
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ N ^ (1 / 1000 : ℝ)) (hV0 : 0 ≤ V) (hV : V ≤ N ^ (1 / 3 : ℝ))
    (hA0 : 0 ≤ A) (hA : A ≤ N ^ (1 / 1000 : ℝ)) :
    4 * V ^ 2 ≤ N ^ (3 : ℕ) ∧ 8 * Q * V ^ 2 ≤ N ^ (3 : ℕ) ∧ 2 * A * V ^ 2 ≤ N ^ (3 : ℕ) := by
  have hN0 := zero_lt_one.trans_le hN
  have hVV : V ^ 2 ≤ N ^ (2 / 3 : ℝ) := by
    apply (pow_le_pow_left₀ hV0 hV 2).trans_eq
    rw [← Real.rpow_mul_natCast hN0.le]
    norm_num
  have hcap (r : ℝ) (hr : r ≤ 3) : N ^ r ≤ N ^ (3 : ℕ) := by
    exact (Real.rpow_le_rpow_of_exponent_le hN hr).trans_eq (Real.rpow_natCast N 3)
  have hf₄ : (4 : ℝ) ≤ N ^ (1 / 1000 : ℝ) := (by norm_num : (4 : ℝ) ≤ 8).trans hfixed
  have hf₂ : (2 : ℝ) ≤ N ^ (1 / 1000 : ℝ) := (by norm_num : (2 : ℝ) ≤ 8).trans hfixed
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (2 / 3 : ℝ) := mul_le_mul hf₄ hVV (sq_nonneg V) (Real.rpow_nonneg hN0.le _)
      _ = N ^ (1 / 1000 + 2 / 3 : ℝ) := (Real.rpow_add hN0 _ _).symm
      _ ≤ _ := hcap _ (by norm_num)
  · calc
      _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (1 / 1000 : ℝ) * N ^ (2 / 3 : ℝ) := by gcongr
      _ = N ^ (2 / 1000 + 2 / 3 : ℝ) := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; norm_num
      _ ≤ _ := hcap _ (by norm_num)
  · calc
      _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (1 / 1000 : ℝ) * N ^ (2 / 3 : ℝ) := by gcongr
      _ = N ^ (2 / 1000 + 2 / 3 : ℝ) := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; norm_num
      _ ≤ _ := hcap _ (by norm_num)

theorem sharedShort_uniform_carrier_caps {N S : ℝ} (hN : 1 ≤ N) (hfixed : 8 ≤ N ^ (1 / 1000 : ℝ))
    (Q V Kt Y : ℕ) (hQ : 0 < Q) (hV : 0 < V)
    (hQN : (Q : ℝ) ≤ N ^ (1 / 1000 : ℝ)) (hVN : (V : ℝ) ≤ N ^ (1 / 3 : ℝ))
    (a : ℤ) (haN : (a.natAbs : ℝ) ≤ N ^ (1 / 1000 : ℝ)) (hS : 0 < S)
    (hKS : (Kt : ℝ) ≤ V / S) (hYS : (Q : ℝ) ^ 2 * Y ≤ S) :
    (∀ k ∈ sharedShortUniformProductLevels V, 0 < k ∧ (k : ℝ) ≤ N ^ (3 : ℕ)) ∧
    (∀ j ∈ sharedShortUniformJoinedLevels Q V, 0 < j ∧ (j : ℝ) ≤ N ^ (3 : ℕ)) ∧
    (∀ w ∈ (sharedShortUniformFrequencies a Kt V Y).erase 0, w ≠ 0 ∧ (w.natAbs : ℝ) ≤ N ^ (3 : ℕ)) := by
  have hc := sharedShort_uniform_polynomial_caps hN hfixed (Nat.cast_nonneg Q) hQN (Nat.cast_nonneg V) hVN
    (Nat.cast_nonneg a.natAbs) haN
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hheight : (sharedShortUniformDifferenceHeight a Kt V Y : ℝ) ≤ N ^ (3 : ℕ) := by
    have he := sharedShort_uniform_difference_height_le hQR (Nat.cast_nonneg Kt) (Nat.cast_nonneg V)
      (Nat.cast_nonneg Y) (Nat.cast_nonneg a.natAbs) hS hKS hYS
    have heq : (sharedShortUniformDifferenceHeight a Kt V Y : ℝ) = 2 * (a.natAbs : ℝ) * Kt * V * Y := by
      simp only [sharedShortUniformDifferenceHeight, Nat.cast_mul, Nat.cast_ofNat]
    exact heq.trans_le (he.trans hc.2.2)
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hh := mem_Icc.mp hk
    exact ⟨(Nat.pow_pos hV).trans_le hh.1, (show (k : ℝ) ≤ 4 * (V : ℝ) ^ 2 by exact_mod_cast hh.2).trans hc.1⟩
  · intro j hj
    have hh := mem_Icc.mp hj
    exact ⟨hh.1, (show (j : ℝ) ≤ 8 * (Q : ℝ) * (V : ℝ) ^ 2 by exact_mod_cast hh.2).trans hc.2.1⟩
  · intro w hw
    have hh : w.natAbs ≤ sharedShortUniformDifferenceHeight a Kt V Y :=
      (DIPoisson.mem_finiteFrequencies _ w).mp (mem_erase.mp hw).2
    exact ⟨(mem_erase.mp hw).1, (show (w.natAbs : ℝ) ≤ sharedShortUniformDifferenceHeight a Kt V Y by exact_mod_cast hh).trans hheight⟩

end
end Erdos287.PairPrimeMoment
