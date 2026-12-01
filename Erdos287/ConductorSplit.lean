import Erdos287.CharacterReduction
import Erdos287.LargeConductors

/-! Small-conductor bounds and the explicit large-conductor mean. -/

namespace Erdos287

open BombieriVinogradov.WeightedBombieriVinogradov
open BombieriVinogradov.VaughanMeanValue

theorem small_conductor_mean_le (X : ℝ) (R : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hsmall : ∀ (d : ℕ) [NeZero d], d ≤ R → ∀ χ : DirichletCharacter ℂ d,
      χ ≠ 1 → maximalPsiNorm X χ ≤ A) :
    primitiveConductorMean X R ≤ (R : ℝ) * A := by
  classical
  unfold primitiveConductorMean
  calc
    _ ≤ ∑ _d ∈ Finset.Icc 1 R, A := by
      apply Finset.sum_le_sum
      intro d hd
      have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
      let : NeZero d := ⟨hdpos.ne'⟩
      have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hdpos
      apply (div_le_iff₀ hφ).mpr
      have hcard : ((BombieriVinogradov.LargeSieve.primitiveCharacters d).erase 1).card ≤ d.totient := by
        calc
          _ ≤ Fintype.card (DirichletCharacter ℂ d) := Finset.card_le_univ _
          _ = d.totient := by
            rw [← Nat.card_eq_fintype_card,
              DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d]
      calc
        nonprincipalPrimitiveMaximalSum X d ≤
            ∑ _χ ∈ (BombieriVinogradov.LargeSieve.primitiveCharacters d).erase 1, A := by
          apply Finset.sum_le_sum
          intro χ hχ
          exact hsmall d (Finset.mem_Icc.mp hd).2 χ (Finset.mem_erase.mp hχ).1
        _ = (((BombieriVinogradov.LargeSieve.primitiveCharacters d).erase 1).card : ℝ) * A := by
          simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d.totient : ℝ) * A := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hA
        _ = _ := mul_comm _ _
    _ = _ := by simp [Nat.card_Icc]

theorem conductor_mean_split_explicit {X A : ℝ} (hX : 2 ≤ X) (R Q : ℕ)
    (hR : 1 ≤ R) (hRQ : R ≤ Q) (hA : 0 ≤ A)
    (hsmall : ∀ (d : ℕ) [NeZero d], d ≤ R → ∀ χ : DirichletCharacter ℂ d,
      χ ≠ 1 → maximalPsiNorm X χ ≤ A) :
    primitiveConductorMean X Q ≤ (R : ℝ) * A +
      (200000 * Real.log (X * Q) ^ 3) *
        (2 * X / R + X ^ (5 / 6 : ℝ) * (2 + Real.log Q) + 2 * X ^ (1 / 2 : ℝ) * Q) := by
  have hsplit := Finset.sum_Ioc_consecutive
    (fun d => nonprincipalPrimitiveMaximalSum X d / (d.totient : ℝ)) (Nat.zero_le R) hRQ
  have hIoc (n : ℕ) : Finset.Ioc 0 n = Finset.Icc 1 n := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have heq : primitiveConductorMean X Q = primitiveConductorMean X R +
      ∑ d ∈ Finset.Ioc R Q, nonprincipalPrimitiveMaximalSum X d / (d.totient : ℝ) := by
    simpa only [primitiveConductorMean, hIoc] using hsplit.symm
  rw [heq]
  exact add_le_add (small_conductor_mean_le X R hA hsmall) (large_conductor_mean_explicit hX R Q hR hRQ)

end Erdos287
