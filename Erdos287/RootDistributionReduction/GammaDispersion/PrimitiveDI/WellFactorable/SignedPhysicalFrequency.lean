import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SignedWindow
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeJointDictionary
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativePhysicalBlock

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset DIMellin
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order

theorem sharedShort_joint_signed_frequency_dictionary (D C P Q U V : ℝ)
    (negativeH negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) :
    (∑ h ∈ frequencyWindow P,
      DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w ↦ B u v w) (typeIFirstSignedFrequency negativeH h)) =
      sharedShortJointSignedBlock D C P Q U V negativeH negativeW B := by
  unfold sharedShortJointSignedBlock typeISecondFixedSignedBlock
  simp only [DIPoisson.blockFrequency, DIPoisson.blockCells, sum_product, typeISecondMixedFrequency_eq, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro h hh
  exact sharedShortSignedWindow_sum negativeW Q _

theorem sharedShort_joint_signed_rounded_frequency (D C Q U V : ℝ) (negativeW : Bool) (Jh : ℕ)
    (B : ℕ → ℕ → ℤ → ℂ) :
    (∑ h ∈ (DIPoisson.finiteFrequencies (secondHWindowEnd Jh)).erase 0,
      DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w ↦ B u v w) h) =
      ∑ negativeH : Bool, ∑ jh ∈ range (Jh + 1),
        sharedShortJointSignedBlock D C (secondHWindowScale jh) Q U V negativeH negativeW B := by
  rw [secondHRounded_signed_sum]
  apply sum_congr rfl
  intro negativeH hnegativeH
  apply sum_congr rfl
  intro jh hjh
  exact sharedShort_joint_signed_frequency_dictionary D C _ Q U V negativeH negativeW B

theorem sharedShortPhysicalBlock_signed_rounded_decomposition (D C Q U V : ℝ) (negativeW : Bool) (Jh : ℕ)
    (B : ℕ → ℕ → ℤ → ℂ) :
    sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
      (typeISecondCompactPNats C) (fun u v w ↦ B u v w) =
    DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
      (typeISecondCompactPNats C) (fun u v w ↦ B u v w) 0 +
    (∑ negativeH : Bool, ∑ jh ∈ range (Jh + 1),
      sharedShortJointSignedBlock D C (secondHWindowScale jh) Q U V negativeH negativeW B) +
    (sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
      (typeISecondCompactPNats C) (fun u v w ↦ B u v w) -
      ∑ h ∈ DIPoisson.finiteFrequencies (secondHWindowEnd Jh),
        DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
          D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
          (typeISecondCompactPNats C) (fun u v w ↦ B u v w) h) := by
  let Fh (h : ℤ) := DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
    D C (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
    (typeISecondCompactPNats C) (fun u v w ↦ B u v w) h
  have hzero : (0 : ℤ) ∈ DIPoisson.finiteFrequencies (secondHWindowEnd Jh) := by simp [DIPoisson.finiteFrequencies]
  have he : (∑ h ∈ DIPoisson.finiteFrequencies (secondHWindowEnd Jh), Fh h) =
      Fh 0 + ∑ h ∈ (DIPoisson.finiteFrequencies (secondHWindowEnd Jh)).erase 0, Fh h :=
    (sum_erase_add _ Fh hzero).symm.trans (add_comm _ _)
  change _ = Fh 0 + _ + (_ - ∑ h ∈ DIPoisson.finiteFrequencies (secondHWindowEnd Jh), Fh h)
  rw [he, sharedShort_joint_signed_rounded_frequency]
  ring

end
end Erdos287.PairPrimeMoment
