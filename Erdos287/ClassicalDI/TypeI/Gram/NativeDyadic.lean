import Erdos287.ClassicalDI.TypeI.Gram.Basic
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.NativeSupport
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Assembly.Windows
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.RoundedWindow
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SignedWindow

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open Finset Erdos287.PairPrimeMoment Erdos287.DIMellin
open scoped SchwartzMap

set_option backward.isDefEq.respectTransparency false

def nativeSignedSource (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ)
    (D C : ℝ) (u : ℕ+) (jv : ℕ) (negative : Bool) (jw : ℕ) : ℂ :=
  typeISecondSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
    D C u (typeISecondWindowPNats (secondHWindowScale jv))
      (sharedShortSignedWindow negative (secondHWindowScale jw)) (typeISecondCompactPNats C)
      (fun v w => typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v w)

theorem source_nonzero_dyadic (D C : ℝ) (u : ℕ+) (Jv Jw : ℕ) (B : ℕ+ → ℤ → ℂ) :
    typeISecondSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C u (typeISecondInitialPNats (secondHWindowEnd Jv))
        ((DIPoisson.finiteFrequencies (secondHWindowEnd Jw)).erase 0) (typeISecondCompactPNats C) B =
      ∑ jv ∈ range (Jv + 1), ∑ negative : Bool, ∑ jw ∈ range (Jw + 1),
        typeISecondSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
          D C u (typeISecondWindowPNats (secondHWindowScale jv))
            (sharedShortSignedWindow negative (secondHWindowScale jw)) (typeISecondCompactPNats C) B := by
  unfold typeISecondSource
  rw [typeISecondInitialPNats_rounded_sum]
  apply sum_congr rfl
  intro jv _
  change (∑ v ∈ typeISecondWindowPNats (secondHWindowScale jv),
    ∑ w ∈ (DIPoisson.finiteFrequencies (secondHWindowEnd Jw)).erase 0, _) = _
  simp_rw [secondHRounded_signed_sum Jw]
  rw [sum_comm]
  apply sum_congr rfl
  intro negative _
  rw [sum_comm]
  apply sum_congr rfl
  intro jw _
  apply sum_congr rfl
  intro v _
  exact (sharedShortSignedWindow_sum negative (secondHWindowScale jw)
    (fun w => B v w * ∑ c ∈ typeISecondCompactPNats C,
      typeISecondCellCount (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C u v c w)).symm

theorem cutoffSquareSource_native_dyadic (f : ArithmeticFunction ℂ) (d : ℕ) (hd : 0 < d)
    (R₀ H₀ ξ : ℝ) (R H : Finset ℕ) (hR : ∀ r ∈ R, 0 < r)
    (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) {D : ℝ} (hD : 0 < D)
    (C : ℝ) (u : ℕ+) (Jv Jw : ℕ)
    (hVs : typeISecondNativeModuli d R H F α β ⊆ typeISecondInitialPNats (secondHWindowEnd Jv))
    (hWs : typeISecondNativeFrequencies A R H F α β ⊆ DIPoisson.finiteFrequencies (secondHWindowEnd Jw)) :
    typeISecondCutoffSquareSource f d R₀ H₀ ξ R H F α β A
      (DICutoff.schwartzPhi DICutoff.order) D C u (typeISecondCompactPNats C) =
      typeISecondSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C u (typeISecondInitialPNats (secondHWindowEnd Jv)) {0} (typeISecondCompactPNats C)
        (fun v w => typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v w) +
      ∑ jv ∈ range (Jv + 1), ∑ negative : Bool, ∑ jw ∈ range (Jw + 1),
        nativeSignedSource f d R₀ H₀ ξ R H F α β A D C u jv negative jw := by
  rw [typeISecondCutoffSquareSource_eq f d hd R₀ H₀ ξ R H hR F α β A _ hD]
  change typeISecondSource (DICutoff.schwartzPhi DICutoff.order)
    (DICutoff.schwartzPhi DICutoff.order) D C u (typeISecondNativeModuli d R H F α β)
      (typeISecondNativeFrequencies A R H F α β) (typeISecondCompactPNats C)
      (fun v w => typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v w) = _
  rw [typeISecondSource_native_completion f d R₀ H₀ ξ R H F α β A _ _ D C u
    (typeISecondCompactPNats C) _ _ hVs hWs]
  unfold nativeSignedSource typeISecondSource
  have hz : (0 : ℤ) ∈ DIPoisson.finiteFrequencies (secondHWindowEnd Jw) := by
    simp [DIPoisson.finiteFrequencies]
  have he := source_nonzero_dyadic D C u Jv Jw
    (fun v w => typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v w)
  unfold typeISecondSource at he
  rw [← he]
  simp only [sum_singleton, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  exact (sum_erase_add _ _ hz).symm.trans (add_comm _ _)

end

end Erdos287.ClassicalDI.TypeI.Gram
