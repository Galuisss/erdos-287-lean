import Erdos287.ClassicalDI.SharedShort.Deletion.Support
import Erdos287.RootDistributionReduction.TypeIISmoothDomain

namespace Erdos287.ClassicalDI.SharedShort.Deletion
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean Generic
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26


section

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
  (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (N : ℝ)
  (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (c a b : ℕ)
  (hS8 : 8 ≤ (2 : ℝ) ^ b)
  (hVM : (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c)
  (hSV : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a)
  (hsep : N ^ b5Tau / 16 ≤ (2 : ℝ) ^ a / (2 : ℝ) ^ b)
  (hprod : (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) * (2 : ℝ) ^ (a + 1) ≤ N ^ (2 : ℕ))
  (hVj : A.primeSlopes (e (.inl 1)) ≤ 2 ^ a)

local notation "R" => actualTypeIIRegion A e hD N hN c a b hS8 hVM hSV hsep hprod hVj

theorem actualTypeIIRegion_mem_of_root_congruences (outer short v₁ v₂ : ℕ)
    (houter : outer ∈ Icc 1 (2 * A.primeSlopes (e (.inl 1)) * 2 ^ c))
    (hs : short ∈ Ico (2 ^ b) (2 ^ (b + 1)))
    (hv₁ : v₁ ∈ Ico (2 ^ a) (2 ^ (a + 1))) (hv₂ : v₂ ∈ Ico (2 ^ a) (2 ^ (a + 1)))
    (hunit : IsUnit (templateRootDifference A (e (.inl 0)) (e (.inl 1)) : ZMod short))
    (hcong₁ : ((outer * v₁ : ℕ) : ZMod short) = (templateRootDifference A (e (.inl 0)) (e (.inl 1)) : ZMod short))
    (hcong₂ : ((outer * v₂ : ℕ) : ZMod short) = (templateRootDifference A (e (.inl 0)) (e (.inl 1)) : ZMod short)) :
    (⟨outer, short, v₁, v₂⟩ : Generic.Index) ∈ (R).domain := by
  classical
  have hsmod : short ∈ (R).moduli := by
    change short ∈ (Icc (2 ^ b) (2 ^ (b + 1) - 1)).filter _
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Ico.mp hs).1, by have := (mem_Ico.mp hs).2; omega⟩, hunit⟩
  have hp₁ : v₁ ∈ (R).progression false outer short := by
    change v₁ ∈ dispersionProgression (2 ^ a - 1) (2 ^ a) outer short _
    apply (dispersionProgression_mem _ _ _ _ _ _).mpr
    exact ⟨by rwa [← dyadic_product_box_eq_Ioc], hcong₁⟩
  have hp₂ : v₂ ∈ (R).progression true outer short := by
    change v₂ ∈ dispersionProgression (2 ^ a - 1) (2 ^ a) outer short _
    apply (dispersionProgression_mem _ _ _ _ _ _).mpr
    exact ⟨by rwa [← dyadic_product_box_eq_Ioc], hcong₂⟩
  exact mem_sigma.mpr ⟨houter, mem_sigma.mpr ⟨hsmod, mem_sigma.mpr ⟨hp₁, hp₂⟩⟩⟩

end

section

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
  (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (N : ℝ)
  (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (c a b : ℕ)
  (hS8 : 8 ≤ (2 : ℝ) ^ b)
  (hVM : (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ (c + 2))
  (hSV : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a)
  (hsep : N ^ b5Tau / 16 ≤ (2 : ℝ) ^ a / (2 : ℝ) ^ b)
  (hprod : (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ (c + 2)) * (2 : ℝ) ^ (a + 1) ≤ N ^ (2 : ℕ))
  (hVj : A.primeSlopes (e (.inl 1)) ≤ 2 ^ a)

local notation "R" => actualTypeIIRegion A e hD N hN (c + 2) a b hS8 hVM hSV hsep hprod hVj

/-- Every nonzero smooth λ-labelled pair lies in the enlarged concrete B5
domain, including the part of the cutoff outside the original dyadic box. -/
theorem actualTypeIIRegion_cutoff_pair_mem (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (short u v₁ v₂ aux₁ r₁ aux₂ r₂ : ℕ)
    (hphi : DICutoff.phi DICutoff.order ((u : ℝ) / (2 : ℝ) ^ c) ≠ 0)
    (hs : short ∈ Ico (2 ^ b) (2 ^ (b + 1)))
    (hv₁ : v₁ ∈ Ico (2 ^ a) (2 ^ (a + 1))) (hv₂ : v₂ ∈ Ico (2 ^ a) (2 ^ (a + 1)))
    (hc₁ : rootColumnCoefficient A SieveModel.preCutoff e lam f short u v₁ aux₁ r₁ ≠ 0)
    (hc₂ : rootColumnCoefficient A SieveModel.preCutoff e lam f short u v₂ aux₂ r₂ ≠ 0) :
    (⟨A.primeSlopes (e (.inl 1)) * u, short, v₁, v₂⟩ : Generic.Index) ∈ (R).domain := by
  have hu := smooth_cutoff_long_bound (by positivity : 0 < (2 : ℝ) ^ c) hphi
  have hdata₁ := rootColumn_fixed_short_data A SieveModel.preCutoff e lam f short u v₁ aux₁ r₁ hc₁
  have hdata₂ := rootColumn_fixed_short_data A SieveModel.preCutoff e lam f short u v₂ aux₂ r₂ hc₂
  have houter : A.primeSlopes (e (.inl 1)) * u ∈ Icc 1 (2 * A.primeSlopes (e (.inl 1)) * 2 ^ (c + 2)) := by
    refine mem_Icc.mpr ⟨Nat.mul_pos (A.primeSlopes_pos _) hu.1, ?_⟩
    have hp : (2 : ℝ) ^ (c + 2) = 4 * (2 : ℝ) ^ c := by rw [pow_add]; norm_num; ring
    have hh := mul_le_mul_of_nonneg_left hu.2 (show (0 : ℝ) ≤ A.primeSlopes (e (.inl 1)) by positivity)
    have hbound : ((A.primeSlopes (e (.inl 1)) * u : ℕ) : ℝ) ≤
        ((2 * A.primeSlopes (e (.inl 1)) * 2 ^ (c + 2) : ℕ) : ℝ) := by
      push_cast
      rw [hp]
      nlinarith only [hh]
    exact_mod_cast hbound
  exact actualTypeIIRegion_mem_of_root_congruences A e hD N hN (c + 2) a b hS8 hVM hSV hsep hprod hVj
    _ short v₁ v₂ houter hs hv₁ hv₂ hdata₁.1 hdata₁.2 hdata₂.2

end


end
end Erdos287.ClassicalDI.SharedShort.Deletion
