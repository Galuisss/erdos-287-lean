import Erdos287.MangoldtPerron
import BombieriVinogradov.Helpers.DirichletCharacter.FiniteWeightedOrthogonality
import BombieriVinogradov.Helpers.ComplexAnalysis.WeightedMangoldtCast

namespace Erdos287.SinglePrimeMoment

noncomputable section

open scoped BigOperators
open BombieriVinogradov.WeightedBombieriVinogradov

/-- Averaging the uniform character error over the full character group costs no factor. -/
theorem psiProgression_error_bound {q : ℕ} [NeZero q] (b : ℕ) (hb : b.Coprime q)
    {T : ℝ} (hT : Real.exp 128 ≤ T) (hq : (q : ℝ) ≤ T) :
    |psiProgression ⌊T⌋₊ q (b : ZMod q) - T / q.totient| ≤
      1000000000000 * T ^ (31 / 32 : ℝ) * (1 + Real.log T) ^ 2 := by
  classical
  let a : (ZMod q)ˣ := ZMod.unitOfCoprime b hb
  let E := 1000000000000 * T ^ (31 / 32 : ℝ) * (1 + Real.log T) ^ 2
  let S : DirichletCharacter ℂ q → ℂ := fun χ ↦
    ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have horth : (∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * S χ) =
      (q.totient : ℂ) * (psiProgression ⌊T⌋₊ q (b : ZMod q) : ℂ) := by
    rw [ofReal_psiProgression]
    convert
      BombieriVinogradov.DirichletCharacter.sum_characters_weighted_eq_totient_mul_residue
        a (Finset.Icc 1 ⌊T⌋₊) (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) using 1 <;>
      simp [S, a, mul_comm]
    apply Finset.sum_congr rfl
    intro n hn
    congr 1
  have hprincipal : (1 : DirichletCharacter ℂ q) ((a : ZMod q)⁻¹) = 1 := by
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply_coe a⁻¹
  have hid : (q.totient : ℂ) *
      ((psiProgression ⌊T⌋₊ q (b : ZMod q) : ℂ) - (T : ℂ) / q.totient) =
      ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) *
        (S χ - (if χ = 1 then (T : ℂ) else 0)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, horth]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hprincipal, one_mul]
    field_simp
  have hnorm : ‖(q.totient : ℂ) *
      ((psiProgression ⌊T⌋₊ q (b : ZMod q) : ℂ) - (T : ℂ) / q.totient)‖ ≤ q.totient * E := by
    rw [hid]
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q,
          ‖χ ((a : ZMod q)⁻¹) * (S χ - (if χ = 1 then (T : ℂ) else 0))‖ := norm_sum_le _ _
      _ ≤ ∑ _χ : DirichletCharacter ℂ q, E := by
        apply Finset.sum_le_sum
        intro χ _
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans
          (by simpa only [one_mul, S] using MangoldtPerron.mangoldt_partialSum_bound χ hT hq)
      _ = q.totient * E := by simp [hcard]
  rw [norm_mul, Complex.norm_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact (mul_le_mul_iff_right₀ hφ).mp hnorm

end

end Erdos287.SinglePrimeMoment
