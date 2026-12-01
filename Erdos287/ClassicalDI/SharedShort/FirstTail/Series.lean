import Erdos287.ClassicalDI.SharedShort.FirstTail.Family
import Erdos287.RootDistributionReduction.GammaDispersion.Nonzero

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actual_tt_frequency_summable (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ)
    (mask : Dispersion.ActualDensityRoot A e N S T short →
      Dispersion.ActualDensityRoot A e N S T short → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    Summable (typeIISharedPairProductFrequencyFamily
      (ι := Dispersion.ActualDensityRoot A e N S T short)
      Dispersion.actualDensityModulus Dispersion.actualDensityResidue
      (actualPairCarrierRootWeight P hN f) V β mask rPhi r hM w L R) := by
  unfold typeIISharedPairProductFrequencyFamily
  apply summable_sum
  intro i hi
  apply summable_sum
  intro z hz
  apply summable_sum
  intro m hm
  apply summable_sum
  intro v hv
  by_cases hp : mask i z m v
  · simp only [hp, ite_true]
    exact (pairDispersionFrequency_summable (true, true)
      (pairProductSchwartz rPhi r hM w L R w L R m v)
      (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)
      (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z) m v).mul_left _
  · simp only [hp, ite_false]
    exact summable_zero

theorem actual_tt_frequency_absolute_summable (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ)
    (mask : Dispersion.ActualDensityRoot A e N S T short →
      Dispersion.ActualDensityRoot A e N S T short → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    Summable (fun h : ℤ => ‖typeIISharedPairProductFrequencyFamily
      (ι := Dispersion.ActualDensityRoot A e N S T short)
      Dispersion.actualDensityModulus Dispersion.actualDensityResidue
      (actualPairCarrierRootWeight P hN f) V β mask rPhi r hM w L R h‖) :=
  (actual_tt_frequency_summable P hN f V β mask rPhi r hM w L R).norm

theorem actual_tt_family_absolute_summable (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ℕ → ArithmeticFunction ℂ)
    (Q V : Finset ℕ) (β : ℕ → ℂ)
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N S T s →
      Dispersion.ActualDensityRoot A e N S T s → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    Summable (fun h : ℤ => ‖∑ s ∈ Q, if h = 0 then 0 else
      typeIISharedPairProductFrequencyFamily (ι := Dispersion.ActualDensityRoot A e N S T s)
        Dispersion.actualDensityModulus Dispersion.actualDensityResidue
        (actualPairCarrierRootWeight P hN (f s)) V β (mask s) rPhi r hM w L R h‖) := by
  apply Summable.norm
  apply summable_sum
  intro s hs
  exact summable_nonzero_frequency (actual_tt_frequency_summable P hN (f s) V β (mask s) rPhi r hM w L R)

end
end Erdos287.ClassicalDI.SharedShort
