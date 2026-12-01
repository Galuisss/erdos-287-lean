import Erdos287.ClassicalDI.SharedShort.FirstTail.RootMass
import Erdos287.RootDistributionReduction.TypeIISharedShort.Frequency.ActualTail

namespace Erdos287.ClassicalDI.SharedShort

noncomputable section

open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients Dispersion.actualDensityLabels retainedAuxiliaryRoots Dispersion.actualDensityModulus Dispersion.actualDensityResidue
  actualPairCarrierRootWeight Dispersion.actualDensityWeight

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actual_frequency_tail_M0
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ))
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hS : S ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hT : T ⊆ typeIWFCarrier N) (hs : 0 < short) (hsN : (short : ℝ) ≤ N ^ (3 : ℕ))
    {M Y B : ℝ} (hM : 1 ≤ M) (hMx : M ≤ N ^ (3 : ℕ)) (hY : 0 < Y)
    (hB0 : 0 ≤ B) (hB : B ≤ N ^ (2 : ℕ))
    (hperiod : ∀ i z : Dispersion.ActualDensityRoot A e N S T short,
      actualPairCarrierRootWeight P hN f i ≠ 0 → actualPairCarrierRootWeight P hN f z ≠ 0 →
      (Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) : ℝ) ≤ B)
    (L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ)
    (hβ : (∑ m ∈ V, ‖β m‖) ≤ N ^ (4 : ℕ))
    (hmn : ∀ m ∈ V, ∀ n ∈ V, M * ((m : ℝ) + n) ≤ 10 * Y)
    (mask : Dispersion.ActualDensityRoot A e N S T short → Dispersion.ActualDensityRoot A e N S T short → ℕ → ℕ → Prop) :
    let F := typeIISharedPairProductFrequencyFamily (ι := Dispersion.ActualDensityRoot A e N S T short)
      Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN f) V β mask
        DICutoff.order DICutoff.order (show 0 < M from zero_lt_one.trans_le hM)
          (Y * N ^ (-typeISmoothingExponent)) L R
    ‖(∑' h : ℤ, if h = 0 then 0 else F h) -
      ∑ h ∈ DIPoisson.finiteFrequencies ⌊typeIISharedFrequencyHeight N M B⌋₊,
        if h = 0 then 0 else F h‖ ≤ N ^ (-80 : ℝ) := by
  dsimp only
  have hN0 := Threshold.pos_of_quarter_le hN
  have hmass := actual_root_norm_mass_M0 (A := A) (e := e) (Aux := S) (WF := T) (short := short) hN P f hf hS hT
  have htail := typeIIShared_pair_frequency_family_tail
    (ι := Dispersion.ActualDensityRoot A e N S T short) Dispersion.actualDensityModulus Dispersion.actualDensityResidue
    (actualPairCarrierRootWeight P hN f) V β mask DICutoff.order DICutoff.order
    (show 0 < M from zero_lt_one.trans_le hM) (Y * N ^ (-typeISmoothingExponent)) L R
    (DIPoisson.finiteFrequencies ⌊typeIISharedFrequencyHeight N M B⌋₊)
    (Real.rpow_nonneg hN0.le (-90 : ℝ))
    (fun i z m hm v hv hi hz => typeIIShared_pair_product_frequency_tail_M26
      (Threshold.legacy_quarter_le hN) hM hMx hY hB0 hB L R _ _ _ _ m v
      (Dispersion.actualDensityResidue_coprime i) (Dispersion.actualDensityResidue_coprime z)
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
end Erdos287.ClassicalDI.SharedShort
