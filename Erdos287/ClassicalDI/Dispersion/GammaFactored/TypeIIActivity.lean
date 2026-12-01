import Erdos287.ClassicalDI.Dispersion.GammaFactored.TypeIIWF
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.WFRow
import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Rows

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  SieveModel.markedCoefficients actualDensityLabels retainedAuxiliaryRoots

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux T : Finset ℕ} {s : ℕ}

theorem actualPairCarrierRootWeight_support (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i : ActualDensityRoot A e N Aux T s) (hi : SharedShort.actualPairCarrierRootWeight P hN f i ≠ 0) :
    (i.1.val.2 * s, i.1.val.1) ∈ P ∧ Squarefree i.1.val.2 ∧ f i.1.val.2 ≠ 0 := by
  have hp : (i.1.val.2 * s, i.1.val.1) ∈ P := by
    by_contra hn
    exact hi (by simp only [SharedShort.actualPairCarrierRootWeight, ite_eq_right hn])
  have hd : actualDensityWeight hN f i ≠ 0 := by
    simpa only [SharedShort.actualPairCarrierRootWeight, ite_eq_left hp] using hi
  have hsf : squarefreeArithmeticFactor f i.1.val.2 ≠ 0 := by
    intro hz
    exact hd (by simp only [actualDensityWeight, retainedRootWFWeight, hz, mul_zero])
  exact ⟨hp, squarefreeArithmeticFactor_support f hsf⟩

theorem actualCoprimeRootWeight_support (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i : ActualDensityRoot A e N Aux T s)
    (hi : SharedShort.actualPairCarrierRootWeight P hN (coprimeWFFactor f s) i ≠ 0) :
    (i.1.val.2 * s, i.1.val.1) ∈ P ∧ Squarefree i.1.val.2 ∧
      i.1.val.2.Coprime s ∧ f i.1.val.2 ≠ 0 := by
  obtain ⟨hp, hsf, hne⟩ := actualPairCarrierRootWeight_support P hN (coprimeWFFactor f s) i hi
  change (if i.1.val.2.Coprime s then f i.1.val.2 else 0) ≠ 0 at hne
  split_ifs at hne with hc
  · exact ⟨hp, hsf, hc, hne⟩
  · exact (hne rfl).elim

theorem gammaPair_main_le_fiftyFour {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {auxBlock mainBlock : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ gammaDyadicPairCarrier e N hN auxBlock mainBlock) :
    (p.1 : ℝ) ≤ N ^ (54 / 100 : ℝ) := by
  have hq := largeGammaCarrier_bounds (Threshold.pos_of_quarter_le hN) (mem_filter.mp (mem_product.mp hp).1).1
  exact hq.2.trans (Real.rpow_le_rpow_of_exponent_le
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le (by norm_num [bs, δ]))

theorem actualCoprimeRootWeight_band (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock c : ℕ) (f : ArithmeticFunction ℂ)
    (i : ActualDensityRoot A e N Aux T s)
    (hi : SharedShort.actualPairCarrierRootWeight (gammaDyadicPairCarrier e N hN auxBlock mainBlock)
      hN (coprimeWFFactor f s) i ≠ 0) (hs : s ∈ Ico (2 ^ c) (2 * 2 ^ c)) :
    wfMainScale mainBlock c ≤ 2 * (i.1.val.2 : ℝ) ∧
      (i.1.val.2 : ℝ) ≤ 2 * wfMainScale mainBlock c ∧
      (2 : ℝ) ^ auxBlock ≤ i.1.val.1 ∧ (i.1.val.1 : ℝ) ≤ 2 * (2 : ℝ) ^ auxBlock := by
  obtain ⟨hp, _, _, _⟩ := actualCoprimeRootWeight_support _ hN f i hi
  obtain ⟨hq, ha⟩ := mem_product.mp hp
  have hg := actualDensityLabel_good i.1
  have hqb := dyadicSlice_positive_bounds _ hq hg.2.2.2.1
  have hab := dyadicSlice_positive_bounds _ ha (Nat.pos_of_ne_zero hg.1.ne_zero)
  have hslo : wfShortScale c ≤ s := by unfold wfShortScale; exact_mod_cast (mem_Ico.mp hs).1
  have hshi : (s : ℝ) ≤ 2 * wfShortScale c := by unfold wfShortScale; exact_mod_cast (mem_Ico.mp hs).2.le
  have hqlo : (2 : ℝ) ^ mainBlock ≤ (i.1.val.2 : ℝ) * s := by exact_mod_cast hqb.1
  have hqhi : (i.1.val.2 : ℝ) * s ≤ 2 * (2 : ℝ) ^ mainBlock := by
    exact_mod_cast (by simpa only [pow_succ, mul_comm] using hqb.2.le)
  have hr0 : 0 ≤ (i.1.val.2 : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold wfMainScale
    apply (div_le_iff₀ (wfShortScale_pos c)).mpr
    calc
      _ ≤ (i.1.val.2 : ℝ) * s := hqlo
      _ ≤ (i.1.val.2 : ℝ) * (2 * wfShortScale c) := mul_le_mul_of_nonneg_left hshi hr0
      _ = _ := by ring
  · unfold wfMainScale
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (wfShortScale_pos c)).mpr
    exact (mul_le_mul_of_nonneg_left hslo hr0).trans hqhi
  · exact_mod_cast hab.1
  · exact_mod_cast (by simpa only [pow_succ, mul_comm] using hab.2.le)

 theorem actualWFRow_active_root (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (P : Finset (ℕ × ℕ)) (f g : ArithmeticFunction ℂ) (C U T V : Finset ℕ)
    (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ)
    (hrow : SharedShort.actualWFRow A e N hN P f g C U T V α β ≠ 0) :
    ∃ s ∈ C, g s ≠ 0 ∧ ∃ u ∈ U, α u ≠ 0 ∧
      ∃ i : ActualDensityRoot A e N (P.image Prod.snd) T s,
        SharedShort.actualPairCarrierRootWeight P hN (coprimeWFFactor f s) i ≠ 0 := by
  classical
  unfold SharedShort.actualWFRow at hrow
  obtain ⟨s, hs, hterm⟩ := exists_ne_zero_of_sum_ne_zero hrow
  have hh := mul_ne_zero_iff.mp hterm
  have hg := (squarefreeArithmeticFactor_support g hh.1).2
  obtain ⟨u, hu, htermu⟩ := exists_ne_zero_of_sum_ne_zero hh.2
  have hu' := mul_ne_zero_iff.mp htermu
  unfold SharedShort.actualPairCarrierUnitShortRow at hu'
  obtain ⟨i, hi, htermi⟩ := exists_ne_zero_of_sum_ne_zero hu'.2
  exact ⟨s, hs, hg, u, hu, hu'.1, i, (mul_ne_zero_iff.mp htermi).1⟩

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
