import Erdos287.RootDistributionReduction.GammaDispersion.RootMass
import Erdos287.RootDistributionReduction.GammaDispersion.WindowL1
import Erdos287.RootDistributionReduction.PrefixZeroMode.HBRawUniform

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap

theorem pairProductSchwartz_norm_le_one (rPhi r : ℕ) {M : ℝ} (hM : 0 < M)
    (w L R : ℝ) (m n : ℕ) (u : ℝ) :
    ‖pairProductSchwartz rPhi r hM w L R w L R m n u‖ ≤ 1 := by
  rw [pairProductSchwartz_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real]
  have h₀ := DICutoff.phi_bounds rPhi (u / M)
  have h₁ := typeILongCutoff_bounds r w L R (u * m)
  have h₂ := typeILongCutoff_bounds r w L R (u * n)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h₀.1,
    abs_of_nonneg h₁.1, abs_of_nonneg h₂.1]
  exact (mul_le_mul (mul_le_mul h₀.2 h₁.2 h₁.1 zero_le_one) h₂.2 h₂.1
    (by positivity)).trans_eq (by ring)

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem actualGammaDensityModulus_bound_M26 {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (i : GammaDensityRoot A e hN) :
    (actualDensityModulus i : ℝ) ≤ N ^ (11 / 20 : ℝ) := by
  have hg := actualDensityLabel_good i.1
  have hq : i.1.val.2 ∈ fusedSieveCarrier N := (mem_product.mp (mem_filter.mp i.1.property).1).2
  have hbound := canonical_prime_modulus_le_small_power_M26 A e hD hN hg.2.2.1
    (fusedSieveCarrier_bounds (one_lt_of_M26_quarter_le hN).le hq).2
  simpa only [actualDensityModulus, mul_one] using hbound

theorem hbRawShortColumn_l1_M26 {k : ℕ} {N V : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (U j a : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (hk : k ≤ 7)
    (eHB : Fin (k + 1) ≃ ↥(selectionᶜ)) (hmax : ∀ i, box (eHB i).val ≤ box (eHB 0).val)
    (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (eHB i).val) ≤ 2 * V) (hVN : 2 * V ≤ N ^ (3 : ℕ)) :
    (∑ m ∈ Icc 1 ⌊2 * V⌋₊, ‖hbRawShortColumn U j a box selection m‖) ≤
      2 * V * N ^ (2 * DITail.omega) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hV0 : 0 ≤ 2 * V := (by positivity : 0 ≤ ∏ i, (2 : ℝ) ^ box (eHB i).val).trans hprod
  calc
    _ ≤ ∑ _m ∈ Icc 1 ⌊2 * V⌋₊, N ^ (2 / (10 : ℝ) ^ 18) := by
      apply sum_le_sum
      intro m hm
      exact hbRawShortColumn_uniform_M26 hk U j a box selection eHB hmax hN hVupper hprod m
        (mem_Icc.mp hm).1 ((by exact_mod_cast (mem_Icc.mp hm).2 : (m : ℝ) ≤ ⌊2 * V⌋₊).trans
          ((Nat.floor_le hV0).trans hVN))
    _ = (⌊2 * V⌋₊ : ℝ) * N ^ (2 * DITail.omega) := by
      rw [show (2 : ℝ) / (10 : ℝ) ^ 18 = 2 * DITail.omega by norm_num [DITail.omega]]
      simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le hV0) (by positivity)

end

end Erdos287.PairPrimeMoment
