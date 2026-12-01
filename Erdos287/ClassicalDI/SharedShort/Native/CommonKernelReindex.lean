import Erdos287.ClassicalDI.SharedShort.Native.RootBoxSourceEnergy
import Erdos287.ClassicalDI.Dispersion.TemplateScale
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonKernelReindex

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  Dispersion.actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus Dispersion.actualDensityWeight actualPairCarrierRootWeight
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedStaticCommonExpression actualSharedFrozenCommonExpression

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedStaticCommonGatedExpression_zero_of_not_reduced_modEq
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (s d m n : ℕ) (hd : 0 < d) (hm : 0 < m)
    (hmn : m.Coprime n) (hgap : ¬m ≡ n [MOD s]) (h : ℤ) :
    actualSharedStaticCommonGatedExpression i z s (d * m) (d * n) (Nat.mul_pos hd hm) h = 0 := by
  have hgcd : Nat.gcd (d * m) (d * n) = d := by rw [Nat.gcd_mul_left, hmn.gcd_eq_one, mul_one]
  unfold actualSharedStaticCommonGatedExpression
  simp only [hgcd, Nat.mul_div_cancel_left _ hd, ite_eq_right hgap]

theorem actualSharedStaticRawCommonFrequencyKernel_zero_of_not_reduced_modEq
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (β : ℕ → ℂ) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ)) (s d : ℕ) (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (m n : ℕ) (hd : 0 < d) (hm : 0 < m) (hmn : m.Coprime n) (hgap : ¬m ≡ n [MOD s]) (h : ℤ) :
    actualSharedStaticRawCommonFrequencyKernel P hN f β ψ s i z (d * m) (d * n) h = 0 := by
  unfold actualSharedStaticRawCommonFrequencyKernel
  simp only [dite_eq_left (Nat.mul_pos hd hm),
    actualSharedStaticCommonGatedExpression_zero_of_not_reduced_modEq i z s d m n hd hm hmn hgap,
    mul_zero, ite_self]

theorem actualSharedStaticRawCommonFrequencyKernel_ordered_short_reindex
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (β : ℕ → ℂ) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ)) (d : ℕ) (hd : 0 < d)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (C V : Finset ℕ) (hV : ∀ m ∈ V, 0 < m)
    (mask : ℕ → ℕ → ℕ → Prop) (h : ℤ) :
    (∑ s ∈ C, ∑ m ∈ V, ∑ n ∈ V with n < m,
      if m.Coprime n ∧ mask s m n then
        actualSharedStaticRawCommonFrequencyKernel P hN f β ψ s i z (d * m) (d * n) h else 0) =
      ∑ m ∈ V, ∑ n ∈ V with n < m, ∑ t ∈ (m - n).divisors,
        if (m - n) / t ∈ C then
          if m.Coprime n ∧ mask ((m - n) / t) m n then
            actualSharedStaticRawCommonFrequencyKernel P hN f β ψ ((m - n) / t) i z (d * m) (d * n) h else 0
        else 0 := by
  apply ordered_short_matrix_reindex
  intro s hs m hm n hn hgap
  by_cases hg : m.Coprime n ∧ mask s m n
  · rw [ite_eq_left hg]
    exact actualSharedStaticRawCommonFrequencyKernel_zero_of_not_reduced_modEq
      P hN f β ψ s d i z m n hd (hV m hm) hg.1 hgap h
  · exact ite_eq_right hg

end
end Erdos287.ClassicalDI.SharedShort.Native
