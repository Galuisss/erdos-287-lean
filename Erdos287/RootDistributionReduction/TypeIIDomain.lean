import Erdos287.RootDistributionReduction.TypeIIRegion
import Erdos287.TypeIIDeletions.Domain

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients AffineDivisorMean TypeIIDeletions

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

/-- The genuine squared HB rows, with their two original retained-divisor
CRT labels and the common short WF factor, lie in the constructed B5 domain. -/
theorem actualTypeIIRegion_hb_pair_mem (u short r₁ r₂ v₁ v₂ : ℕ)
    (hu : u ∈ Finset.Ico (2 ^ c) (2 ^ (c + 1)))
    (hshort : short ∈ Finset.Ico (2 ^ b) (2 ^ (b + 1)))
    (hv₁ : v₁ ∈ Finset.Ico (2 ^ a) (2 ^ (a + 1))) (hv₂ : v₂ ∈ Finset.Ico (2 ^ a) (2 ^ (a + 1)))
    (d₁ f₁ d₂ f₂ : Fin n → ℕ)
    (hc₁ : rootCRTCompatible A (preSieveCutoff sieveDimension) (e (.inl 1))
      (extendDivisor e d₁) (extendDivisor e f₁) (r₁ * short))
    (hc₂ : rootCRTCompatible A (preSieveCutoff sieveDimension) (e (.inl 1))
      (extendDivisor e d₂) (extendDivisor e f₂) (r₂ * short))
    (hclass₁ : u * v₁ ≡ A.primeForm (e (.inl 0)) (rootCRTResidue A (preSieveCutoff sieveDimension) (e (.inl 1))
      (extendDivisor e d₁) (extendDivisor e f₁) (r₁ * short))
      [MOD primeModulus A (preSieveCutoff sieveDimension) (e (.inl 0))
        (addSiftingDivisor (extendDivisor e d₁) (e (.inl 1)) (r₁ * short)) (extendDivisor e f₁)])
    (hclass₂ : u * v₂ ≡ A.primeForm (e (.inl 0)) (rootCRTResidue A (preSieveCutoff sieveDimension) (e (.inl 1))
      (extendDivisor e d₂) (extendDivisor e f₂) (r₂ * short))
      [MOD primeModulus A (preSieveCutoff sieveDimension) (e (.inl 0))
        (addSiftingDivisor (extendDivisor e d₂) (e (.inl 1)) (r₂ * short)) (extendDivisor e f₂)]) :
    (⟨A.primeSlopes (e (.inl 1)) * u, short, v₁, v₂⟩ : TypeIIDeletions.Index) ∈ (R).domain := by
  classical
  have hij : e (.inl 0) ≠ e (.inl 1) := by
    intro hh
    have hfin : (0 : Fin 2) = 1 := Sum.inl.inj (e.injective hh)
    have hv := congrArg Fin.val hfin
    norm_num at hv
  have hrootUnit := fixed_template_root_factor_isUnit A (preSieveCutoff sieveDimension) (e (.inl 0)) (e (.inl 1))
    (extendDivisor e d₁) (extendDivisor e f₁) (r₁ * short) short (dvd_mul_left short r₁) hij
    (extendDivisor_marked e d₁ 0) (extendDivisor_marked e f₁ 0) hc₁
  have houter : A.primeSlopes (e (.inl 1)) * u ∈ Finset.Icc 1 (2 * A.primeSlopes (e (.inl 1)) * 2 ^ c) := by
    have hu0 : 0 < u := (Nat.two_pow_pos c).trans_le (Finset.mem_Ico.mp hu).1
    have hule := (Finset.mem_Ico.mp hu).2.le
    rw [pow_succ] at hule
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos (A.primeSlopes_pos _) hu0, ?_⟩
    nlinarith only [Nat.mul_le_mul_left (A.primeSlopes (e (.inl 1))) hule]
  have hsmod : short ∈ (R).moduli := by
    change short ∈ (Finset.Icc (2 ^ b) (2 ^ (b + 1) - 1)).filter
      (fun s ↦ IsUnit (templateRootDifference A (e (.inl 0)) (e (.inl 1)) : ZMod s))
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hshort).1, ?_⟩, hrootUnit⟩
    have hh := (Finset.mem_Ico.mp hshort).2
    omega
  have hprogress₁ : v₁ ∈ (R).progression false (A.primeSlopes (e (.inl 1)) * u) short := by
    change v₁ ∈ dispersionProgression (2 ^ a - 1) (2 ^ a) (A.primeSlopes (e (.inl 1)) * u) short
      (templateRootDifference A (e (.inl 0)) (e (.inl 1)))
    apply (dispersionProgression_mem _ _ _ _ _ _).mpr
    constructor
    · rwa [← dyadic_product_box_eq_Ioc]
    · exact root_product_congruence_factor_fixed A (preSieveCutoff sieveDimension) (e (.inl 0)) (e (.inl 1))
        (extendDivisor e d₁) (extendDivisor e f₁) (r₁ * short) u v₁ short (dvd_mul_left short r₁) hc₁ hclass₁
  have hprogress₂ : v₂ ∈ (R).progression true (A.primeSlopes (e (.inl 1)) * u) short := by
    change v₂ ∈ dispersionProgression (2 ^ a - 1) (2 ^ a) (A.primeSlopes (e (.inl 1)) * u) short
      (templateRootDifference A (e (.inl 0)) (e (.inl 1)))
    apply (dispersionProgression_mem _ _ _ _ _ _).mpr
    constructor
    · rwa [← dyadic_product_box_eq_Ioc]
    · exact root_product_congruence_factor_fixed A (preSieveCutoff sieveDimension) (e (.inl 0)) (e (.inl 1))
        (extendDivisor e d₂) (extendDivisor e f₂) (r₂ * short) u v₂ short (dvd_mul_left short r₂) hc₂ hclass₂
  exact Finset.mem_sigma.mpr ⟨houter, Finset.mem_sigma.mpr ⟨hsmod, Finset.mem_sigma.mpr ⟨hprogress₁, hprogress₂⟩⟩⟩

theorem actualTypeIIRegion_domain_second_moment :
    (∑ z ∈ (R).domain, (R).indexWeight z ^ 2) ≤ (R).volume * Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) :=
  (R).domain_second_moment

end

end

end Erdos287.PairPrimeMoment
