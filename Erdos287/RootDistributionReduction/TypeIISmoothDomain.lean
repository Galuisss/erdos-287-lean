import Erdos287.RootDistributionReduction.TypeIISmoothGeometry
import Erdos287.RootDistributionReduction.TypeIIDomain
import Erdos287.RootDistributionReduction.TypeIISupport
import Erdos287.RootDistributionReduction.CRTLabelSeparation

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset AffineDivisorMean TypeIIDeletions

theorem rootColumn_fixed_short_data {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (short u v aux r : ℕ) (hc : rootColumnCoefficient A U e lam f short u v aux r ≠ 0) :
    IsUnit (templateRootDifference A (e (.inl 0)) (e (.inl 1)) : ZMod short) ∧
      ((A.primeSlopes (e (.inl 1)) * u * v : ℕ) : ZMod short) =
        (templateRootDifference A (e (.inl 0)) (e (.inl 1)) : ZMod short) := by
  obtain ⟨p, hp⟩ := (rootColumnCoefficient_support A U e lam f short u v aux r hc).1
  have hh := (mem_retainedCRTLabelFiber A U e lam.support (r * short) (u * v) aux p).mp hp
  have hij : e (.inl 0) ≠ e (.inl 1) := by
    intro heq
    have hfin : (0 : Fin 2) = 1 := Sum.inl.inj (e.injective heq)
    have hval := congrArg Fin.val hfin
    norm_num at hval
  exact ⟨fixed_template_root_factor_isUnit A U (e (.inl 0)) (e (.inl 1))
      (extendDivisor e p.1) (extendDivisor e p.2) (r * short) short (dvd_mul_left short r) hij
      (extendDivisor_marked e p.1 0) (extendDivisor_marked e p.2 0) hh.2.2.2.1,
    root_product_congruence_factor_fixed A U (e (.inl 0)) (e (.inl 1))
      (extendDivisor e p.1) (extendDivisor e p.2) (r * short) u v short (dvd_mul_left short r)
      hh.2.2.2.1 hh.2.2.2.2⟩

attribute [local irreducible] sieveDimension M26

section

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
  (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (N : ℝ)
  (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (c a b : ℕ)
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
    (⟨outer, short, v₁, v₂⟩ : Index) ∈ (R).domain := by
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
  (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (c a b : ℕ)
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
    (hc₁ : rootColumnCoefficient A (preSieveCutoff sieveDimension) e lam f short u v₁ aux₁ r₁ ≠ 0)
    (hc₂ : rootColumnCoefficient A (preSieveCutoff sieveDimension) e lam f short u v₂ aux₂ r₂ ≠ 0) :
    (⟨A.primeSlopes (e (.inl 1)) * u, short, v₁, v₂⟩ : Index) ∈ (R).domain := by
  have hu := smooth_cutoff_long_bound (by positivity : 0 < (2 : ℝ) ^ c) hphi
  have hdata₁ := rootColumn_fixed_short_data A (preSieveCutoff sieveDimension) e lam f short u v₁ aux₁ r₁ hc₁
  have hdata₂ := rootColumn_fixed_short_data A (preSieveCutoff sieveDimension) e lam f short u v₂ aux₂ r₂ hc₂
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

end Erdos287.PairPrimeMoment
