import Erdos287.ClassicalDI.TypeI.Gram.Active
import Erdos287.ClassicalDI.TypeI.Gram.Diagonal

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open Finset Erdos287.PairPrimeMoment
open scoped SchwartzMap

set_option backward.isDefEq.respectTransparency false

def nativeShells (d : ℕ) (R : Finset ℕ) (Jv Jw : ℕ) : Finset (ℕ × Bool × ℕ) :=
  (activeModulusIndices d R Jv) ×ˢ (univ ×ˢ range (Jw + 1))

def classSignedSource (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ζ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (A : ℤ) (D C : ℝ) (u : ℕ+) (s : ℕ × Bool × ℕ) : ℝ :=
  ∑ α : ZMod F, ∑ β : ZMod F,
    ‖nativeSignedSource f d R₀ H₀ ζ R H F α β A D C u s.1 s.2.1 s.2.2‖

theorem nativeShells_card (d : ℕ) (R : Finset ℕ) (Jv Jw : ℕ) :
    ((nativeShells d R Jv Jw).card : ℝ) ≤ 2 * (Jv + 1 : ℕ) * (Jw + 1 : ℕ) := by
  have hc : (activeModulusIndices d R Jv).card ≤ Jv + 1 :=
    (card_filter_le _ _).trans_eq (card_range _)
  have hh := Nat.mul_le_mul_right (2 * (Jw + 1)) hc
  have hhR : (((activeModulusIndices d R Jv).card * (2 * (Jw + 1)) : ℕ) : ℝ) ≤
      (((Jv + 1) * (2 * (Jw + 1)) : ℕ) : ℝ) := by exact_mod_cast hh
  simpa only [nativeShells, card_product, card_univ, Fintype.card_bool, card_range,
    Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_comm, mul_left_comm] using hhR

theorem finite_class_shell_exchange {ι : Type*} (S : Finset ι) (F : ℕ) [NeZero F]
    (G : ι → ZMod F → ZMod F → ℝ) :
    (∑ α : ZMod F, ∑ β : ZMod F, ∑ s ∈ S, G s α β) =
      ∑ s ∈ S, ∑ α : ZMod F, ∑ β : ZMod F, G s α β := by
  calc
    _ = ∑ α : ZMod F, ∑ s ∈ S, ∑ β : ZMod F, G s α β := by
      apply sum_congr rfl
      intro α _
      rw [sum_comm]
    _ = _ := sum_comm

theorem cutoffClassSource_decomposition_le (f : ArithmeticFunction ℂ) (d : ℕ) (hd : 0 < d)
    (R₀ H₀ ζ : ℝ) (R H : Finset ℕ) (hR : ∀ r ∈ R, 0 < r)
    (F : ℕ) [NeZero F] (A : ℤ) {D : ℝ} (hD : 0 < D) (C : ℝ) (u : ℕ+) (Jv Jw : ℕ)
    (hVs : ∀ α β : ZMod F, typeISecondNativeModuli d R H F α β ⊆
      typeISecondInitialPNats (secondHWindowEnd Jv))
    (hWs : ∀ α β : ZMod F, typeISecondNativeFrequencies A R H F α β ⊆
      DIPoisson.finiteFrequencies (secondHWindowEnd Jw)) :
    cutoffClassSource f d R₀ H₀ ζ R H F A D C u ≤
      classZeroSource f d R₀ H₀ ζ R H F A D C u (typeISecondInitialPNats (secondHWindowEnd Jv)) +
        ∑ s ∈ nativeShells d R Jv Jw, classSignedSource f d R₀ H₀ ζ R H F A D C u s := by
  have hper (α β : ZMod F) :
      ‖typeISecondCutoffSquareSource f d R₀ H₀ ζ R H F α β A
        (DICutoff.schwartzPhi DICutoff.order) D C u (typeISecondCompactPNats C)‖ ≤
      ‖typeISecondSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C u (typeISecondInitialPNats (secondHWindowEnd Jv)) {0} (typeISecondCompactPNats C)
        (fun v w => typeIFirstNativeB f d R₀ H₀ ζ R H F α β A v w)‖ +
      ∑ s ∈ nativeShells d R Jv Jw, ‖nativeSignedSource f d R₀ H₀ ζ R H F α β A D C u s.1 s.2.1 s.2.2‖ := by
    rw [cutoffSquareSource_active_dyadic f d hd R₀ H₀ ζ R H hR F α β A hD C u Jv Jw (hVs α β) (hWs α β)]
    apply (norm_add_le _ _).trans
    apply add_le_add le_rfl
    simpa only [nativeShells, sum_product] using norm_sum_le
      (nativeShells d R Jv Jw)
      (fun s => nativeSignedSource f d R₀ H₀ ζ R H F α β A D C u s.1 s.2.1 s.2.2)
  have hh := sum_le_sum (s := (univ : Finset (ZMod F))) (fun α _ =>
    sum_le_sum (s := (univ : Finset (ZMod F))) (fun β _ => hper α β))
  simp only [sum_add_distrib] at hh
  rw [finite_class_shell_exchange] at hh
  exact hh

end

end Erdos287.ClassicalDI.TypeI.Gram
