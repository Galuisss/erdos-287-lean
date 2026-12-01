import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Cutoff
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Tail.Trim
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Gamma
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.GammaZero

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

theorem typeISecondNativeKernel_norm_le_one (c v : ℕ+) (u : ℕ) (w n : ℤ) :
    ‖typeISecondNativeKernel c v u w n‖ ≤ 1 := by
  classical
  unfold typeISecondNativeKernel Kloosterman.reciprocalPhase
  split_ifs
  · rw [Kloosterman.stdAddChar_norm]
  · simp only [norm_zero, zero_le_one]

theorem typeISecondWZero_phi_norm (t : ℝ) :
    ‖DICutoff.schwartzPhi DICutoff.order t‖ ≤ 1 := by
  simpa only [DICutoff.schwartzPhi_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (DICutoff.phi_bounds DICutoff.order t).1] using
    (DICutoff.phi_bounds DICutoff.order t).2

theorem typeISecondCellCount_cutoff_norm {D : ℝ} (hD : 1 ≤ D) (C : ℝ)
    (u v c : ℕ+) (w : ℤ) :
    ‖typeISecondCellCount (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C u v c w‖ ≤ 7 * D := by
  have hD0 : 0 < D := by linarith
  have hn : ‖∑ n ∈ Icc 0 ⌈5 * D⌉₊, typeIFirstNativeKernel c ((u : ℕ) * n) v w *
      DICutoff.schwartzPhi DICutoff.order ((n : ℝ) / D)‖ ≤ 7 * D := by
    calc
      _ ≤ ∑ n ∈ Icc 0 ⌈5 * D⌉₊, ‖typeIFirstNativeKernel c ((u : ℕ) * n) v w *
          DICutoff.schwartzPhi DICutoff.order ((n : ℝ) / D)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Icc 0 ⌈5 * D⌉₊, (1 : ℝ) := by
        apply sum_le_sum
        intro n hn
        rw [norm_mul, ← typeISecondNativeKernel_nat c v (u : ℕ) n w]
        exact mul_le_one₀ (typeISecondNativeKernel_norm_le_one c v u w n)
          (norm_nonneg _) (typeISecondWZero_phi_norm _)
      _ = (⌈5 * D⌉₊ : ℝ) + 1 := by simp
      _ ≤ _ := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 5 * D)]
  rw [typeISecondCellCount_eq_unmasked, typeISecondNativeKernel_cutoff_finite_nat hD0, norm_mul]
  exact (mul_le_mul (typeISecondWZero_phi_norm _) hn (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)

theorem typeISecondWZeroSource_bound {D C : ℝ} (hD : 1 ≤ D) (hC : 1 ≤ C)
    (u : ℕ+) (Vs Cs : Finset ℕ+) (B : ℕ+ → ℤ → ℂ) :
    ‖typeISecondSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C u Vs {0} Cs B‖ ≤ 100 * C * D * ∑ v ∈ Vs, ‖B v 0‖ := by
  classical
  have hD0 : 0 ≤ D := by linarith
  have hC0 : 0 < C := by linarith
  have he : typeISecondSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C u Vs {0} Cs B =
    typeISecondSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C u Vs {0} (typeISecondTailCTrim C Cs) B := by
    rw [typeISecondSource_eq_blockCount, typeISecondSource_eq_blockCount]
    exact typeISecondTail_blockCount_trim hC0 D {u} Vs {0} Cs _
  have hcard : ((typeISecondTailCTrim C Cs).card : ℝ) ≤ 5 * C :=
    DIZeroFrequency.card_pnat_le _ (by positivity) (fun c hc ↦ (mem_filter.mp hc).2)
  rw [he]
  unfold typeISecondSource
  simp only [sum_singleton]
  calc
    _ ≤ ∑ v ∈ Vs, ‖B v 0 * ∑ c ∈ typeISecondTailCTrim C Cs,
        typeISecondCellCount (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order) D C u v c 0‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ Vs, ‖B v 0‖ * (((typeISecondTailCTrim C Cs).card : ℝ) * (7 * D)) := by
      apply sum_le_sum
      intro v hv
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (norm_sum_le _ _).trans
      exact (sum_le_sum (fun c hc ↦ typeISecondCellCount_cutoff_norm hD C u v c 0)).trans_eq (by simp)
    _ = ((typeISecondTailCTrim C Cs).card : ℝ) * (7 * D) * ∑ v ∈ Vs, ‖B v 0‖ := by rw [← sum_mul]; ring
    _ ≤ (5 * C) * (7 * D) * ∑ v ∈ Vs, ‖B v 0‖ := by gcongr
    _ = 35 * C * D * ∑ v ∈ Vs, ‖B v 0‖ := by ring
    _ ≤ 100 * C * D * ∑ v ∈ Vs, ‖B v 0‖ := by gcongr; norm_num

end

end Erdos287.PairPrimeMoment


namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26 typeIFirstGammaModulus

def typeISecondGammaWZeroL1 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ) (B : ℤ)
    (D C : ℝ) (Vs : Finset ℕ+)
    (Cs : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℕ+) : ℝ :=
  ∑ aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock,
    actualAuxiliaryRootMass A e N hN aux.val *
      ∑ a : ZMod (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux),
      ∑ b : ZMod (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux),
        ‖typeISecondSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
          D C (typeISecondGammaUnit A e N hN auxBlock mainBlock aux) Vs {0} (Cs aux)
          (typeISecondNativeB f d R₀ H₀ ξ R H
            (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) a b B)‖

theorem typeISecondGammaWZeroL1_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (f : ArithmeticFunction ℂ) (hf : ∀ m, ‖f m‖ ≤ (m.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (R H : Finset ℕ) (R₀ H₀ ξ : ℝ) (hR₀ : 0 ≤ R₀)
    (d : ℕ) (hd : 0 < d) (B : ℤ) (hB : B ≠ 0) (Vs : Finset ℕ+)
    (hR : ∀ r ∈ R, 0 < r ∧ R₀ ≤ r ∧ ((d * r : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (hH : ∀ h ∈ H, 0 < h)
    (hprod : ∀ r ∈ R, ∀ h ∈ H, ((r * h : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    {D C : ℝ} (hD : 1 ≤ D) (hC : 1 ≤ C)
    (Cs : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℕ+) :
    typeISecondGammaWZeroL1 A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H B D C Vs Cs ≤
      100 * C * D * (N ^ (4 / (10 : ℝ) ^ 18) * (2 : ℝ) ^ auxBlock * R.card * H.card) := by
  classical
  have hbase := typeIFirstGammaZero_l1_M26 A e N hN auxBlock mainBlock f hf R H R₀ H₀ ξ hR₀ d hd B hB
    (Vs.image (fun v : ℕ+ ↦ (v : ℕ))) hR hH hprod
    (fun aux a b ↦ typeIFirstRowCarrier R H (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) a b ×ˢ
      typeIFirstRowCarrier R H (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) a b)
    (fun _ _ _ ↦ Subset.rfl)
  simp only [typeIFirstNativeSubB_native] at hbase
  simp_rw [sum_image (fun (v : ℕ+) _ (w : ℕ+) _ he ↦ PNat.coe_injective he)] at hbase
  have hC0 : 0 ≤ C := by linarith
  have hD0 : 0 ≤ D := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ 100 * C * D))
  unfold typeISecondGammaWZeroL1
  rw [mul_sum]
  apply sum_le_sum
  intro aux haux
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (actualAuxiliaryRootMass_nonneg A e N hN aux.val)
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  exact typeISecondWZeroSource_bound hD hC _ Vs (Cs aux) _

end

end Erdos287.PairPrimeMoment
#print axioms Erdos287.PairPrimeMoment.typeISecondCellCount_cutoff_norm
#print axioms Erdos287.PairPrimeMoment.typeISecondWZeroSource_bound
#print axioms Erdos287.PairPrimeMoment.typeISecondGammaWZeroL1_bound_M26
