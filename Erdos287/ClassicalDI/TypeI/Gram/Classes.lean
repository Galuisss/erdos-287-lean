import Erdos287.ClassicalDI.TypeI.Gram.NativeDyadic
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.ClassSupport
import Mathlib.Algebra.Order.Chebyshev

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open Finset Erdos287.PairPrimeMoment

set_option backward.isDefEq.respectTransparency false

theorem rowCarrier_empty_of_not_support (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (α β : ZMod F) (h : (α, β) ∉ typeIFirstRowClassSupport R H F) :
    typeIFirstRowCarrier R H F α β = ∅ := by
  exact not_nonempty_iff_eq_empty.mp (fun hn => h ((mem_typeIFirstRowClassSupport R H F α β).mpr hn))

theorem nativeB_zero_of_not_support (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ)
    (h : (α, β) ∉ typeIFirstRowClassSupport R H F) (v : ℕ) (w : ℤ) :
    typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v w = 0 := by
  simp only [typeIFirstNativeB, typeIFirstNativeFibre,
    rowCarrier_empty_of_not_support R H F α β h, empty_product, filter_empty, sum_empty]

theorem nativeSignedSource_zero_of_not_support (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) (D C : ℝ) (u : ℕ+)
    (jv : ℕ) (negative : Bool) (jw : ℕ) (h : (α, β) ∉ typeIFirstRowClassSupport R H F) :
    nativeSignedSource f d R₀ H₀ ξ R H F α β A D C u jv negative jw = 0 := by
  simp only [nativeSignedSource, typeISecondSource,
    nativeB_zero_of_not_support f d R₀ H₀ ξ R H F α β A h, zero_mul, sum_const_zero]

theorem class_norm_sum_sq_le (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (Z : ZMod F → ZMod F → ℂ)
    (hZ : ∀ α β, (α, β) ∉ typeIFirstRowClassSupport R H F → Z α β = 0) :
    (∑ α : ZMod F, ∑ β : ZMod F, ‖Z α β‖) ^ 2 ≤
      ((F : ℝ) * (min F H.card : ℕ)) *
        ∑ α : ZMod F, ∑ β : ZMod F, ‖Z α β‖ ^ 2 := by
  let S := typeIFirstRowClassSupport R H F
  have he : (∑ p ∈ S, ‖Z p.1 p.2‖) = ∑ p : ZMod F × ZMod F, ‖Z p.1 p.2‖ := by
    apply sum_subset (subset_univ S)
    intro p _ hp
    simp only [hZ p.1 p.2 hp, norm_zero]
  have hcard : (S.card : ℝ) ≤ (F : ℝ) * (min F H.card : ℕ) := by
    exact_mod_cast typeIFirstRowClassSupport_card_le R H F
  have hE : (∑ p ∈ S, ‖Z p.1 p.2‖ ^ 2) ≤ ∑ p : ZMod F × ZMod F, ‖Z p.1 p.2‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)
  have hc := sq_sum_le_card_mul_sum_sq (s := S) (f := fun p => ‖Z p.1 p.2‖)
  rw [he] at hc
  simp only [Fintype.sum_prod_type] at hc
  apply hc.trans
  simpa only [Fintype.sum_prod_type] using mul_le_mul hcard hE
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

end

end Erdos287.ClassicalDI.TypeI.Gram
