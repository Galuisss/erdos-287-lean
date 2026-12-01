import Erdos287.RootDistributionReduction.TypeIISharedShort.Frequency.WeightedFamily
import Erdos287.RootDistributionReduction.TypeIISharedShort.Frequency.PointPayment
import Erdos287.RootDistributionReduction.TypeIISharedShort.Frequency.RootMass

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients actualDensityLabels retainedAuxiliaryRoots actualDensityModulus actualDensityResidue
  actualPairCarrierRootWeight actualDensityWeight

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualShared_frequency_tail_M26 {H : ℕ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ))
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ H)
    (hH : H + 1 ≤ 3000000000000000000)
    (hS : S ⊆ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (hT : T ⊆ typeIWFCarrier N) (hs : 0 < short) (hsN : (short : ℝ) ≤ N ^ (3 : ℕ))
    {M Y B : ℝ} (hM : 1 ≤ M) (hMx : M ≤ N ^ (3 : ℕ)) (hY : 0 < Y)
    (hB0 : 0 ≤ B) (hB : B ≤ N ^ (2 : ℕ))
    (hperiod : ∀ i z : ActualDensityRoot A e N S T short,
      actualPairCarrierRootWeight P hN f i ≠ 0 → actualPairCarrierRootWeight P hN f z ≠ 0 →
      (Nat.lcm (actualDensityModulus i) (actualDensityModulus z) : ℝ) ≤ B)
    (L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ)
    (hβ : (∑ m ∈ V, ‖β m‖) ≤ N ^ (4 : ℕ))
    (hmn : ∀ m ∈ V, ∀ n ∈ V, M * ((m : ℝ) + n) ≤ 10 * Y)
    (mask : ActualDensityRoot A e N S T short → ActualDensityRoot A e N S T short → ℕ → ℕ → Prop) :
    let F := typeIISharedPairProductFrequencyFamily (ι := ActualDensityRoot A e N S T short)
      actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN f) V β mask
        DICutoff.order DICutoff.order (show 0 < M from zero_lt_one.trans_le hM)
          (Y * N ^ (-typeISmoothingExponent)) L R
    ‖(∑' h : ℤ, if h = 0 then 0 else F h) -
      ∑ h ∈ DIPoisson.finiteFrequencies ⌊typeIISharedFrequencyHeight N M B⌋₊,
        if h = 0 then 0 else F h‖ ≤ N ^ (-80 : ℝ) := by
  dsimp only
  have hN0 := pos_of_M26_quarter_le hN
  have hmass := actualShared_root_norm_mass_M26 hN hD P hP f hf hH hS hT hs hsN
  have htail := typeIIShared_pair_frequency_family_tail
    (ι := ActualDensityRoot A e N S T short) actualDensityModulus actualDensityResidue
    (actualPairCarrierRootWeight P hN f) V β mask DICutoff.order DICutoff.order
    (show 0 < M from zero_lt_one.trans_le hM) (Y * N ^ (-typeISmoothingExponent)) L R
    (DIPoisson.finiteFrequencies ⌊typeIISharedFrequencyHeight N M B⌋₊)
    (Real.rpow_nonneg hN0.le (-90 : ℝ))
    (fun i z m hm v hv hi hz => typeIIShared_pair_product_frequency_tail_M26
      hN hM hMx hY hB0 hB L R _ _ _ _ m v
      (actualDensityResidue_coprime i) (actualDensityResidue_coprime z)
      (hperiod i z hi hz) (hmn m hm v hv))
  apply htail.trans
  calc
    _ ≤ N ^ (-90 : ℝ) * N ^ (2 : ℕ) * (N ^ (4 : ℕ)) ^ (2 : ℕ) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sum_nonneg fun i hi => norm_nonneg _) hmass 2) (Real.rpow_nonneg hN0.le _)
      · exact pow_le_pow_left₀ (sum_nonneg fun m hm => norm_nonneg _) hβ 2
      · exact sq_nonneg _
      · positivity
    _ = N ^ (-80 : ℝ) := by
      rw [← pow_mul, ← Real.rpow_natCast N 2, ← Real.rpow_natCast N (4 * 2),
        ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      norm_num

end
end Erdos287.PairPrimeMoment
