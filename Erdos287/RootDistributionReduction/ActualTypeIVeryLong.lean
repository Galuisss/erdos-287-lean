import Erdos287.RootDistributionReduction.ActualTypeIRow
import Erdos287.RootDistributionReduction.TypeIActiveWindow

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

theorem actualTypeILabelRow_active_short {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux r : ℕ) (V : Finset ℕ) (β : ℕ → ℂ)
    (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (L R X Y : ℕ) :
    actualTypeILabelRow A e N hN f short aux r V β σ block j box L R X Y =
      actualTypeILabelRow A e N hN f short aux r
        (activeTypeIShorts V (hbBoxLeft (dyadicHBCutoff block) j box
          (hbBoxOuterSelection σ block j box)) L R X Y) β σ block j box L R X Y := by
  classical
  unfold actualTypeILabelRow
  split_ifs with h
  · letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * short))) :=
      ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    exact hbTypeIRootRow_active_short _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · rfl

theorem actualTypeIRow_active_short {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℂ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (L R X Y : ℕ) :
    actualTypeIRow A e N hN f T V β σ block j box L R X Y =
      actualTypeIRow A e N hN f T
        (activeTypeIShorts V (hbBoxLeft (dyadicHBCutoff block) j box
          (hbBoxOuterSelection σ block j box)) L R X Y) β σ block j box L R X Y := by
  unfold actualTypeIRow
  apply sum_congr rfl
  intro aux haux
  exact sum_congr rfl (fun r hr ↦ actualTypeILabelRow_active_short A e N hN f 1 aux r V β σ block j box L R X Y)

/-- No short-support budget is assumed: the actual long box and the original
sharp product window force the complementary support. -/
theorem actualTypeIRow_veryLong_window_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) (T V : Finset ℕ)
    (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N ^ (27 / 50 : ℝ)) (hV : ∀ v ∈ V, 0 < v)
    {B T₀ : ℕ} (hB : 0 < B) (hT₀N : (T₀ : ℝ) ≤ 10 * N)
    (hBT : B ≤ A.primeForm (e (.inl 0)) T₀) {σ : ℝ} {block j : ℕ} (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length B)
    (hI : hbBoxTypeI σ block j box) (hVeryLong : hbBoxVeryLong N σ block j box)
    (a L R X Y : ℕ) (hL : 1 ≤ L)
    (hR : (R : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hY : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    ‖actualTypeIRow A e N hN f T V
      (fun v ↦ (dyadicArithmeticFactor (hbBoxRight (dyadicHBCutoff block) j box
        (hbBoxOuterSelection σ block j box)) a v : ℂ)) σ block j box L R X Y‖ ≤ N ^ (97 / 100 : ℝ) := by
  rw [actualTypeIRow_active_short A e N hN f T V _ σ block j box L R X Y]
  apply actualTypeIRow_veryLong_bound_M26 A e hD hN f hf T _ hT _ hB hT₀N hBT hj hj4 box hbox hI a L R X Y hL hR
  exact activeTypeIShorts_veryLong_bounds (pos_of_M26_quarter_le hN) (one_lt_of_M26_quarter_le hN).le
    V _ L R X Y hV (fun u hu ↦ hbBoxVeryLong_support box hVeryLong hu) hY

end

end Erdos287.PairPrimeMoment
