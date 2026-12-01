import Erdos287.ClassicalDI.Dispersion.GammaFactored.Core
import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.Prefix

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored

noncomputable section

open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem unitWFCoprimePoint_sub_prefix {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D m : ℕ) (hTS : T * S ≤ D ^ 2) :
    unitWFCoprimePoint A e N hN f g P T S m - unitWFCoprimePrefixPoint A e N hN f g P T S K D m =
      unitWFCoprimeTailPoint A e N hN f g P T S K D m := by
  classical
  unfold unitWFCoprimePoint unitWFCoprimePrefixPoint unitWFCoprimeTailPoint
  rw [finite_commonMoebius_exchange, finite_commonMoebius_exchange, ← sum_sub_distrib]
  apply sum_congr rfl
  intro r hr
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro s hs
  rw [← sub_mul]
  change ((if r.Coprime s then (1 : ℂ) else 0) - commonMoebiusPrefix K D r s) * _ = _
  rw [commonMoebiusPrefix_error r s K D (mem_Icc.mp hr).1 (mem_Icc.mp hs).1
    ((Nat.mul_le_mul (mem_Icc.mp hr).2 (mem_Icc.mp hs).2).trans hTS)]

theorem divisorFilter_apply (d : ℕ) (f : ArithmeticFunction ℂ) (r : ℕ) :
    divisorFilter d f r = if d ∣ r then squarefreeArithmeticFactor f r else 0 := rfl

theorem squarefree_divisorFilter_apply (d : ℕ) (f : ArithmeticFunction ℂ) (r : ℕ) :
    squarefreeArithmeticFactor (divisorFilter d f) r =
      if d ∣ r then squarefreeArithmeticFactor f r else 0 := by
  simp only [squarefreeArithmeticFactor_apply, divisorFilter_apply]
  by_cases hr : Squarefree r <;> by_cases hd : d ∣ r <;>
    simp only [hr, hd, ite_true, ite_false]

theorem divisorFilter_norm (d : ℕ) (f : ArithmeticFunction ℂ) (r : ℕ) :
    ‖divisorFilter d f r‖ ≤ ‖f r‖ := by
  rw [divisorFilter_apply]
  split_ifs
  · exact squarefreeArithmeticFactor_norm f r
  · simp only [norm_zero]
    exact norm_nonneg _

theorem divisorFilter_support (d : ℕ) (f : ArithmeticFunction ℂ) {r : ℕ}
    (hr : divisorFilter d f r ≠ 0) : d ∣ r ∧ f r ≠ 0 := by
  rw [divisorFilter_apply] at hr
  split_ifs at hr with hd
  · exact ⟨hd, (squarefreeArithmeticFactor_support f hr).2⟩
  · exact (hr rfl).elim

theorem retainedRootWFWeight_divisorFilter_apply {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (d aux r : ℕ) (hcop : aux.Coprime (preSieveModulus U A.modulus)) (a : ℕ) :
    retainedRootWFWeight A U e lam (divisorFilter d f) aux r hcop a =
      if d ∣ r then retainedRootWFWeight A U e lam f aux r hcop a else 0 := by
  unfold retainedRootWFWeight
  rw [squarefree_divisorFilter_apply]
  split_ifs <;> simp only [mul_zero]

theorem actualTypeILabelRow_divisorFilter {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (d short aux r : ℕ) (V : Finset ℕ) (β : ℕ → ℂ)
    (σ₀ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (L R X Y : ℕ) :
    TypeI.actualTypeILabelRow A e N hN (divisorFilter d f) short aux r V β σ₀ block j box L R X Y =
      if d ∣ r then TypeI.actualTypeILabelRow A e N hN f short aux r V β σ₀ block j box L R X Y else 0 := by
  classical
  unfold TypeI.actualTypeILabelRow
  by_cases hd : d ∣ r
  · simp only [hd, ite_true]
    split_ifs
    · unfold hbTypeIRootRow retainedRootWFWeight
      simp only [squarefree_divisorFilter_apply, hd, ite_true]
    · rfl
  · simp only [hd, ite_false]
    split_ifs
    · unfold hbTypeIRootRow retainedRootWFWeight
      simp only [squarefree_divisorFilter_apply, hd, ite_false,
        mul_zero, zero_mul, sum_const_zero]
    · rfl


end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
