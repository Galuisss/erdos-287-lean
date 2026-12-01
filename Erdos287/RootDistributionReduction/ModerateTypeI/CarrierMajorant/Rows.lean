import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Intervals
import Erdos287.RootDistributionReduction.MovingWindowFourier

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def coprimeWFFactor (f : ArithmeticFunction ℂ) (s : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun r ↦ if r.Coprime s then f r else 0, by split_ifs <;> simp only [ArithmeticFunction.map_zero]⟩

def additiveWFTwist {q : ℕ} [NeZero q] (f : ArithmeticFunction ℂ) (m : ZMod q) : ArithmeticFunction ℂ :=
  ⟨fun r ↦ f r * ZMod.stdAddChar (m * (r : ZMod q)), by rw [ArithmeticFunction.map_zero, zero_mul]⟩

theorem additiveWFTwist_norm {q : ℕ} [NeZero q] (f : ArithmeticFunction ℂ) (m : ZMod q) (r : ℕ) :
    ‖additiveWFTwist f m r‖ = ‖f r‖ := by
  change ‖f r * ZMod.stdAddChar (m * (r : ZMod q))‖ = _
  rw [norm_mul, Kloosterman.stdAddChar_norm, mul_one]

theorem additiveWFTwist_support {q : ℕ} [NeZero q] (f : ArithmeticFunction ℂ) (m : ZMod q) {r : ℕ}
    (hr : additiveWFTwist f m r ≠ 0) : f r ≠ 0 := by
  intro hf
  apply hr
  change f r * ZMod.stdAddChar (m * (r : ZMod q)) = 0
  rw [hf, zero_mul]

theorem additiveWFTwist_support_le {q : ℕ} [NeZero q] (f : ArithmeticFunction ℂ) (m : ZMod q)
    (U : ℝ) (hf : ∀ r, f r ≠ 0 → (r : ℝ) ≤ U) (r : ℕ) (hr : additiveWFTwist f m r ≠ 0) : (r : ℝ) ≤ U :=
  hf r (additiveWFTwist_support f m hr)

theorem coprimeWFFactor_norm (f : ArithmeticFunction ℂ) (s r : ℕ) : ‖coprimeWFFactor f s r‖ ≤ ‖f r‖ := by
  change ‖if r.Coprime s then f r else 0‖ ≤ ‖f r‖
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem actualUnitLabelShortRow_sf_scaling {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (short aux r : ℕ) (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) (z : ℂ)
    (hf : squarefreeArithmeticFactor g r = z * squarefreeArithmeticFactor f r) :
    actualUnitLabelShortRow A e N hN g short aux r V β u =
      z * actualUnitLabelShortRow A e N hN f short aux r V β u := by
  classical
  unfold actualUnitLabelShortRow
  by_cases h : actualPoissonLabelGood A e N short aux r
  · simp only [dite_eq_left h, unitRootShortRow, retainedRootWFWeight, hf, mul_sum]
    apply sum_congr rfl
    intro a ha
    ring
  · simp only [dite_eq_right h, mul_zero]

theorem actualUnitLabelShortRow_coprime_twist {n q : ℕ} [NeZero q] (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (m : ZMod q) (short aux r : ℕ) (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) :
    actualUnitLabelShortRow A e N hN (coprimeWFFactor (additiveWFTwist f m) short) short aux r V β u =
      ZMod.stdAddChar (m * (r : ZMod q)) *
        actualUnitLabelShortRow A e N hN (coprimeWFFactor f short) short aux r V β u := by
  apply actualUnitLabelShortRow_sf_scaling
  change (if Squarefree r then (if r.Coprime short then f r * ZMod.stdAddChar (m * (r : ZMod q)) else 0) else 0) =
    ZMod.stdAddChar (m * (r : ZMod q)) * (if Squarefree r then (if r.Coprime short then f r else 0) else 0)
  split_ifs <;> ring

theorem actualAuxUnitShortRow_coprime_twist {n q : ℕ} [NeZero q] (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (m : ZMod q) (short aux : ℕ) (T V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) :
    actualAuxUnitShortRow A e N hN (coprimeWFFactor (additiveWFTwist f m) short) {aux} T V β short u =
      ∑ r ∈ T, ZMod.stdAddChar (m * (r : ZMod q)) *
        actualUnitLabelShortRow A e N hN (coprimeWFFactor f short) short aux r V β u := by
  classical
  simp only [actualAuxUnitShortRow, sum_singleton, actualUnitLabelShortRow_coprime_twist]

theorem actualUnitLabelShortRow_interval {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux r L R : ℕ) (hshort : Squarefree short)
    (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) :
    actualUnitLabelShortRow A e N hN (rootShortFactor ((Ioc L R).filter Squarefree) f short) short aux r V β u =
      if L < r * short ∧ r * short ≤ R then
        actualUnitLabelShortRow A e N hN (coprimeWFFactor f short) short aux r V β u else 0 := by
  classical
  have hf : squarefreeArithmeticFactor (rootShortFactor ((Ioc L R).filter Squarefree) f short) r =
      (if L < r * short ∧ r * short ≤ R then (1 : ℂ) else 0) * squarefreeArithmeticFactor (coprimeWFFactor f short) r := by
    change (if Squarefree r then
      (if r * short ∈ (Ioc L R).filter Squarefree ∧ r.Coprime short then f r else 0) else 0) =
      (if L < r * short ∧ r * short ≤ R then (1 : ℂ) else 0) *
        (if Squarefree r then (if r.Coprime short then f r else 0) else 0)
    by_cases hr : Squarefree r
    · by_cases hc : r.Coprime short
      · have hp : Squarefree (r * short) := (Nat.squarefree_mul hc).mpr ⟨hr, hshort⟩
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        simp only [hr, hc, hp, ite_true, and_true]
        by_cases hi : L < r * short ∧ r * short ≤ R <;>
          simp only [hi, ite_true, ite_false, true_and, false_and, and_true, and_false, one_mul, zero_mul]
      · simp only [hr, hc, ite_true, ite_false, and_false, mul_zero]
    · simp only [hr, ite_false, mul_zero]
  have h := actualUnitLabelShortRow_sf_scaling A e N hN (coprimeWFFactor f short)
    (rootShortFactor ((Ioc L R).filter Squarefree) f short) short aux r V β u _ hf
  by_cases hi : L < r * short ∧ r * short ≤ R <;>
    simpa only [hi, ite_true, ite_false, true_and, false_and, and_true, and_false, one_mul, zero_mul] using h

theorem actualAuxUnitShortRow_interval {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux L R : ℕ) (hshort : Squarefree short)
    (T V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) :
    actualAuxUnitShortRow A e N hN (rootShortFactor ((Ioc L R).filter Squarefree) f short) {aux} T V β short u =
      ∑ r ∈ T, if L < r * short ∧ r * short ≤ R then
        actualUnitLabelShortRow A e N hN (coprimeWFFactor f short) short aux r V β u else 0 := by
  classical
  simp only [actualAuxUnitShortRow, sum_singleton, actualUnitLabelShortRow_interval A e N hN f short aux _ L R hshort V β u]

theorem actualAuxUnitShortRow_interval_majorant {n q : ℕ} [NeZero q] (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux L R : ℕ) (hshort : Squarefree short) (hs : 0 < short)
    (hLR : L ≤ R) (hR : R < q) (T V : Finset ℕ) (hT : ∀ r ∈ T, r < q) (β : ℕ → ℂ) (u : ℕ) :
    ‖actualAuxUnitShortRow A e N hN (rootShortFactor ((Ioc L R).filter Squarefree) f short) {aux} T V β short u‖ ^ 2 ≤
      (3 + 2 * Real.log q) * ∑ m : ZMod q, intervalFrequencyEnvelope q (-m) *
        ‖actualAuxUnitShortRow A e N hN (coprimeWFFactor (additiveWFTwist f m) short) {aux} T V β short u‖ ^ 2 := by
  rw [actualAuxUnitShortRow_interval A e N hN f short aux L R hshort T V β u]
  have h := moving_product_row_sq_le (q := q) T (fun _ ↦ (1 : ℂ))
    (fun _ r ↦ actualUnitLabelShortRow A e N hN (coprimeWFFactor f short) short aux r V β u) hLR hs hR hT
  simpa only [one_mul, Nat.mul_comm, actualAuxUnitShortRow_coprime_twist] using h

end

end Erdos287.PairPrimeMoment
