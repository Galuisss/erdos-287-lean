import Erdos287.ClassicalDI.TypeI.FirstCauchy
import Erdos287.ClassicalDI.TypeI.NativeMass
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GramCompletionNat
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GramSourceNorm

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open Finset MeasureTheory Erdos287.PairPrimeMoment
open scoped SchwartzMap

set_option backward.isDefEq.respectTransparency false

def classMellinSquare (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (c : ℕ) (A : ℤ) (u : ℕ) : ℝ :=
  ∑ α : ZMod F, ∑ β : ZMod F,
    ‖typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A u‖ ^ 2

def cutoffClassSource (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (A : ℤ) (D C : ℝ) (u : ℕ+) : ℝ :=
  ∑ α : ZMod F, ∑ β : ZMod F,
    ‖typeISecondCutoffSquareSource f d R₀ H₀ ξ R H F α β A
      (DICutoff.schwartzPhi DICutoff.order) D C u (typeISecondCompactPNats C)‖

theorem classMellinSquare_nonneg (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (c : ℕ) (A : ℤ) (u : ℕ) :
    0 ≤ classMellinSquare f d R₀ H₀ ξ R H F c A u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem cutoffClassSource_nonneg (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (A : ℤ) (D C : ℝ) (u : ℕ+) :
    0 ≤ cutoffClassSource f d R₀ H₀ ξ R H F A D C u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

theorem classMellinSquare_integrable (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ : ℝ) (hR₀ : 0 ≤ R₀) (R H : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r ∧ R₀ ≤ r) (F : ℕ) [NeZero F]
    (c : ℕ) (A : ℤ) (u : ℕ) :
    Integrable (fun ξ : ℝ => (1 + ξ ^ 2)⁻¹ * classMellinSquare f d R₀ H₀ ξ R H F c A u) := by
  simp only [classMellinSquare, mul_sum]
  exact integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ =>
    typeIFirstPrincipalMellinRow_cauchy_integrable f d R₀ H₀ hR₀ R H hR F α β c A u

theorem cutoffClassSource_integrable (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ : ℝ) (hR₀ : 0 ≤ R₀) (R H : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r ∧ R₀ ≤ r) (F : ℕ) [NeZero F]
    (A : ℤ) (D C : ℝ) (u : ℕ+) :
    Integrable (fun ξ : ℝ => (1 + ξ ^ 2)⁻¹ * cutoffClassSource f d R₀ H₀ ξ R H F A D C u) := by
  simp only [cutoffClassSource, mul_sum]
  exact integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ =>
    typeISecondCutoffSquareSource_norm_integrable f d R₀ H₀ hR₀ R H hR F α β A D C u _

theorem classMellinSquare_complete (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (A : ℤ) (u : ℕ+)
    {D C : ℝ} (hD : 0 < D) (hC : 0 < C) (Cb Ns : Finset ℕ)
    (hCb : ∀ c ∈ Cb, C ≤ c ∧ (c : ℝ) ≤ 2 * C)
    (hNs : ∀ n ∈ Ns, D ≤ n ∧ (n : ℝ) ≤ 2 * D) :
    (∑ c ∈ Cb, ∑ n ∈ Ns, classMellinSquare f d R₀ H₀ ξ R H F c A ((u : ℕ) * n)) ≤
      cutoffClassSource f d R₀ H₀ ξ R H F A D C u := by
  unfold classMellinSquare cutoffClassSource
  have he : (∑ c ∈ Cb, ∑ n ∈ Ns, ∑ α : ZMod F, ∑ β : ZMod F,
      ‖typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A ((u : ℕ) * n)‖ ^ 2) =
      ∑ α : ZMod F, ∑ β : ZMod F, ∑ c ∈ Cb, ∑ n ∈ Ns,
        ‖typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A ((u : ℕ) * n)‖ ^ 2 := by
    conv_lhs =>
      arg 2
      ext c
      rw [sum_comm]
      arg 2
      ext α
      rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro α _
    rw [sum_comm]
  rw [he]
  exact sum_le_sum fun α _ => sum_le_sum fun β _ =>
    typeISecondCutoffSquareSource_nat_majorant f d R₀ H₀ ξ R H F α β A hD hC u Cb Ns hCb hNs

end

end Erdos287.ClassicalDI.TypeI.Gram
