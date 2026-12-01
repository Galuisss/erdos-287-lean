import Erdos287.ClassicalDI.Dispersion.GammaStretchedSummation
import Erdos287.ClassicalDI.Dispersion.GammaStretchedReference
import Erdos287.ClassicalDI.Dispersion.FinalAssembly
import Erdos287.ClassicalDI.NonSpectral.ReferenceBudget
import Erdos287.RootDistributionReduction.FiniteAbelNorm

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment Erdos287.FactorableUpper

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem largeGammaBudget_of_spectral_box_bounds (hbox : SpectralGammaBoxBounds) : LargeGammaBudget := by
  intro A hD N hN i j hij
  let e := SieveModelIntegral.twoMarkedEquiv i j hij
  let L := Template145.sieveWindowLower N
  let R := Template145.sieveWindowUpper N
  letI : NeZero (codeModulus N) := ⟨codeModulus_ne_zero_M26 (Threshold.legacy_quarter_le hN)⟩
  have hN0 := Threshold.pos_of_quarter_le hN
  have hw := Template145.sieveWindow_bounds (thousand_le_of_quarter_le hN)
  have hNL : N ≤ (L : ℝ) := hw.1
  have hRN : (R : ℝ) ≤ 40 * N := hw.2.1
  have hwindow : N / 1000 ≤ (R : ℝ) - L := hw.2.2
  have hLR : L ≤ R := by exact_mod_cast (show (L : ℝ) ≤ R by linarith only [hwindow, hN0])
  have hforms : A.primeForm (e (.inl 0)) L ≤ A.primeForm (e (.inl 0)) R := by
    unfold IntegerTemplate.primeForm
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hLR) 1
  have hstart : N ≤ (A.primeForm (e (.inl 0)) L : ℝ) :=
    hNL.trans (by exact_mod_cast (primeForm_gt_variable A (e (.inl 0)) L).le)
  have hlog : 1 ≤ Real.log (A.primeForm (e (.inl 0)) L) :=
    (Threshold.one_le_log_of_quarter_le hN).trans (Real.log_le_log hN0 hstart)
  have hAbel := finiteAbelTransform_norm_le _ _ hforms hlog
    (canonicalGammaLargeUnitPrimeError A e N hN L R) ((200 * A.modulus * N) * Real.exp (-((Real.log N) ^ (1 / 100 : ℝ)) / 4))
    (fun t ht => canonicalGamma_prefix_stretched_bound hbox A e hD N hN L R t hNL hRN (mem_Icc.mp ht).2)
  have href := gamma_stretched_error_le_reference A hD hN L R hwindow
  have hFinal : ‖finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
      (canonicalGammaLargeUnitPrimeError A e N hN L R)‖ ≤ (5 / 1000000 : ℝ) * reference A N L R := by
    exact hAbel.trans href
  simpa only [e, L, R, SieveModelIntegral.twoMarkedEquiv_first, SieveModel.pairReference] using hFinal

theorem tailStatement_of_spectral_box_bounds (hbox : SpectralGammaBoxBounds) : TailStatement :=
  tailStatement_of_largeGammaBudget (largeGammaBudget_of_spectral_box_bounds hbox)

end
end Erdos287.ClassicalDI.Dispersion
