import Erdos287.ClassicalDI.TypeI.PrefixExchange
import Erdos287.ClassicalDI.TypeI.Interval
import Erdos287.ClassicalDI.Dispersion.GammaDyadic

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

def typeIMainLower (N : ℝ) (b : ℕ) : ℕ :=
  max ⌊N ^ (49 / 100 : ℝ)⌋₊ (2 ^ b - 1)

def typeIMainUpper (N : ℝ) (b : ℕ) : ℕ :=
  min ⌊N ^ (bs + 4 * δ ^ 2)⌋₊ (2 ^ (b + 1) - 1)

theorem mem_typeIMainCarrier_iff (N : ℝ) (b q : ℕ) :
    q ∈ dyadicSlice (Dispersion.largeGammaCarrier N) b ↔
      typeIMainLower N b < q ∧ q ≤ typeIMainUpper N b := by
  classical
  have hp : 0 < (2 : ℕ) ^ b := pow_pos (by omega) _
  have hp' : 0 < (2 : ℕ) ^ (b + 1) := pow_pos (by omega) _
  constructor
  · intro hq
    have hmem := (mem_filter.mp hq).1
    have hq0 := (mem_Icc.mp (mem_filter.mp hmem).1).1
    have hb := dyadicSlice_positive_bounds _ hq hq0
    have hf := mem_Icc.mp (mem_filter.mp hmem).1
    have hl := (mem_filter.mp hmem).2
    unfold typeIMainLower typeIMainUpper
    omega
  · intro hq
    have hbounds : 2 ^ b ≤ q ∧ q < 2 ^ (b + 1) := by
      unfold typeIMainLower typeIMainUpper at hq
      omega
    have hq0 : 1 ≤ q := hp.trans_le hbounds.1
    have hl : ⌊N ^ (49 / 100 : ℝ)⌋₊ < q := (le_max_left _ _).trans_lt hq.1
    have hu : q ≤ ⌊N ^ (bs + 4 * δ ^ 2)⌋₊ := hq.2.trans (min_le_left _ _)
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq0, hu⟩, hl⟩, ?_⟩
    exact Nat.log_eq_of_pow_le_of_lt_pow hbounds.1 hbounds.2

def actualTypeIPairCarrier {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : 1 < N) (auxBlock mainBlock : ℕ) : Finset (ℕ × ℕ) :=
  dyadicSlice (Dispersion.largeGammaCarrier N) mainBlock ×ˢ
    dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support) auxBlock

theorem actualTypeIPairCarrier_mem {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : 1 < N) (auxBlock mainBlock q aux : ℕ) :
    (q, aux) ∈ actualTypeIPairCarrier e N hN auxBlock mainBlock ↔
      (typeIMainLower N mainBlock < q ∧ q ≤ typeIMainUpper N mainBlock) ∧
        aux ∈ dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support) auxBlock := by
  simp only [actualTypeIPairCarrier, mem_product, mem_typeIMainCarrier_iff]

theorem actualTypeIPairCarrier_aux_sum {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : 1 < N) (auxBlock mainBlock q : ℕ) (F : ℕ → ℂ) :
    (∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
      if (q, aux) ∈ actualTypeIPairCarrier e N hN auxBlock mainBlock then F aux else 0) =
    ∑ aux ∈ dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support) auxBlock,
      if typeIMainLower N mainBlock < q ∧ q ≤ typeIMainUpper N mainBlock then F aux else 0 := by
  classical
  simp_rw [actualTypeIPairCarrier_mem]
  unfold dyadicSlice
  rw [sum_filter]
  apply sum_congr rfl
  intro aux ha
  simp only [mem_filter, ha, true_and]
  split_ifs <;> simp_all

private theorem finite_interval_exchange (R C V Q : Finset ℕ) (g β : ℕ → ℂ)
    (P : ℕ → ℕ → Prop) [∀ r c, Decidable (P r c)] (F : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ r ∈ R, ∑ c ∈ C, g c * ∑ aux ∈ Q,
      if P r c then ∑ v ∈ V, β v * F r c aux v else 0) =
      ∑ aux ∈ Q, ∑ c ∈ C, ∑ v ∈ V, (g c * β v) *
        ∑ r ∈ R, if P r c then F r c aux v else 0 := by
  classical
  have hp (r c aux : ℕ) :
      g c * (if P r c then ∑ v ∈ V, β v * F r c aux v else 0) =
        ∑ v ∈ V, (g c * β v) * (if P r c then F r c aux v else 0) := by
    by_cases h : P r c <;> simp only [h, ite_true, ite_false, mul_zero, sum_const_zero, mul_sum, mul_assoc]
  simp only [mul_sum]
  simp_rw [hp]
  simp_rw [sum_comm (s := C) (t := Q)]
  rw [sum_comm (s := R) (t := Q)]
  apply sum_congr rfl
  intro aux haux
  rw [sum_comm (s := R) (t := C)]
  apply sum_congr rfl
  intro c hc
  rw [sum_comm (s := R) (t := V)]

theorem actualFirstPrefixFourier_eq_interval_blocks {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (auxBlock mainBlock T S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (M twist H : ℝ) :
    actualFirstPrefixFourier A e N hN f g (actualTypeIPairCarrier e N hN auxBlock mainBlock)
      T S K D V β DICutoff.order M twist (fun _ => H) =
      ∑ d ∈ (Icc 1 D).filter (· ≤ K), (ArithmeticFunction.moebius d : ℂ) *
        actualFirstIntervalBlock A e N hN f g auxBlock d β M twist H
          (fun _ => typeIMainLower N mainBlock) (fun _ => typeIMainUpper N mainBlock)
          (Icc 1 (T / d)) (Icc 1 (S / d)) V := by
  classical
  rw [actualFirstPrefixFourier_eq_scaled_rows]
  apply sum_congr rfl
  intro d hd
  apply congrArg (fun z : ℂ => (ArithmeticFunction.moebius d : ℂ) * z)
  simp_rw [actualTypeIPairCarrier_aux_sum e N hN auxBlock mainBlock]
  rw [actualFirstIntervalBlock_eq_full_labels]
  exact finite_interval_exchange (Icc 1 (T / d)) (Icc 1 (S / d)) V
    (dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support) auxBlock)
    (fun c => squarefreeArithmeticFactor g (d * c)) β
    (fun r c => typeIMainLower N mainBlock < (d * r) * (d * c) ∧
      (d * r) * (d * c) ≤ typeIMainUpper N mainBlock)
    (fun r c aux v => actualFirstFourierModel A e N hN f DICutoff.order M twist H
      (d * c) aux (d * r) v)

end
end Erdos287.ClassicalDI.TypeI
