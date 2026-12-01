import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.StaticSupport
import Erdos287.ClassicalDI.SharedShort.Native.BaseCompatibility
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ClassWeight
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticSupport
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.BaseCompatibility

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset
open scoped Classical

theorem sharedWFRootCorrection_complete_signed (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] (ht : 0 < t)
    (a b₁ b₂ m₀ sign : ℤ) (h h' s s' n₂ n₂' : ℕ)
    (hs : (n₁ : ℤ) - n₂ = (s : ℤ) * t) (hs' : (n₁ : ℤ) - n₂' = (s' : ℤ) * t)
    (hn : n₂ ≡ n₂' [MOD t * ℓ * (Δ * q₁ * q₂)]) (hh : h ≡ h' [MOD Δ * q₁ * q₂]) :
    sharedWFRootCorrection Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ (sign * (h : ℤ)) s n₂ =
      sharedWFRootCorrection Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ (sign * (h' : ℤ)) s' n₂' := by
  let D := Δ * q₁ * q₂
  have htD : t * D ∣ t * ℓ * D := ⟨ℓ, by ring⟩
  have hsD := sharedShort_quotient_nat_class n₁ n₂ n₂' s s' t D ht hs hs' (hn.of_dvd htD)
  have hnD := hn.of_dvd (dvd_mul_left D (t * ℓ))
  apply sharedWFRootCorrection_congr Δ q₁ q₂ r₁ r₂ n₁ D
    (dvd_mul_of_dvd_left (dvd_mul_right Δ q₁) q₂)
    ((dvd_mul_left q₁ Δ).trans (dvd_mul_right (Δ * q₁) q₂)) (dvd_mul_left q₂ (Δ * q₁))
  · simpa only [Int.cast_mul, Int.cast_natCast] using congrArg (fun x : ZMod D ↦ (sign : ZMod D) * x)
      ((ZMod.natCast_eq_natCast_iff h h' D).mpr hh)
  · exact (ZMod.natCast_eq_natCast_iff s s' D).mpr hsD
  · exact (ZMod.natCast_eq_natCast_iff n₂ n₂' D).mpr hnD

def sharedShortGatedClassPhase (b : PrimitiveBaseGates) (Δ q₁ q₂ r₁ r₂ n₁ : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] (a b₁ b₂ m₀ sign : ℤ) (s : ℕ → ℕ) (p : ℕ × ℕ) : ℂ :=
  if b.gate n₁ p.1 ∧ (s p.1).Coprime (Δ * q₁ * q₂) then
    sharedWFRootCorrection Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ (sign * (p.2 : ℤ)) (s p.1) p.1
  else 0

theorem sharedShortGatedClassPhase_norm_le (b : PrimitiveBaseGates) (Δ q₁ q₂ r₁ r₂ n₁ : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] (a b₁ b₂ m₀ sign : ℤ) (s : ℕ → ℕ) (p : ℕ × ℕ) :
    ‖sharedShortGatedClassPhase b Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ sign s p‖ ≤ 1 := by
  unfold sharedShortGatedClassPhase
  split_ifs
  · exact (sharedWFRootCorrection_norm Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ _ _ _).le
  · simp only [norm_zero, zero_le_one]

theorem sharedShortGatedClassPhase_congr (b : PrimitiveBaseGates) (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] (ht : 0 < t) (hb : b.period ∣ Δ * q₁ * q₂)
    (a b₁ b₂ m₀ sign : ℤ) (s : ℕ → ℕ) (p q : ℕ × ℕ)
    (hp : (n₁ : ℤ) - p.1 = (s p.1 : ℤ) * t) (hq : (n₁ : ℤ) - q.1 = (s q.1 : ℤ) * t)
    (he : sharedShortClassIndex (t * ℓ) (Δ * q₁ * q₂) p = sharedShortClassIndex (t * ℓ) (Δ * q₁ * q₂) q) :
    sharedShortGatedClassPhase b Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ sign s p =
      sharedShortGatedClassPhase b Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ sign s q := by
  let D := Δ * q₁ * q₂
  have hn : p.1 ≡ q.1 [MOD t * ℓ * D] := congrArg Prod.fst he
  have hh : p.2 ≡ q.2 [MOD D] := congrArg Prod.snd he
  have htD : t * D ∣ t * ℓ * D := ⟨ℓ, by ring⟩
  have hsD := sharedShort_quotient_nat_class n₁ p.1 q.1 (s p.1) (s q.1) t D ht hp hq (hn.of_dvd htD)
  have hnR := hn.of_dvd ((Nat.dvd_lcm_right b.leftModulus b.rightModulus).trans
    (hb.trans (dvd_mul_left D (t * ℓ))))
  have hg : b.gate n₁ p.1 ↔ b.gate n₁ q.1 := by
    simp only [PrimitiveBaseGates.gate, coprime_iff_of_modEq b.rightModulus p.1 q.1 hnR,
      longInverseResidue_eq_of_modEq b.rightModulus b.rightCoefficient p.1 q.1 hnR]
  have hsc : (s p.1).Coprime (Δ * q₁ * q₂) ↔ (s q.1).Coprime (Δ * q₁ * q₂) :=
    coprime_iff_of_modEq D (s p.1) (s q.1) hsD
  have hc := sharedWFRootCorrection_complete_signed Δ q₁ q₂ r₁ r₂ n₁ t ℓ ht
    a b₁ b₂ m₀ sign p.2 q.2 (s p.1) (s q.1) p.1 q.1 hp hq hn hh
  simp only [sharedShortGatedClassPhase, hg, hsc, hc]

def sharedShortGatedClassWeight (N H : Finset ℕ) (b : PrimitiveBaseGates) (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] (a b₁ b₂ m₀ sign : ℤ) (s : ℕ → ℕ) (c : ℕ × ℕ) : ℂ :=
  finiteClassWeight (N ×ˢ H) (sharedShortClassIndex (t * ℓ) (Δ * q₁ * q₂))
    (sharedShortGatedClassPhase b Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ sign s) c

theorem sharedShortGatedClassWeight_norm_le (N H : Finset ℕ) (b : PrimitiveBaseGates)
    (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ) [NeZero Δ] [NeZero q₁] [NeZero q₂]
    (a b₁ b₂ m₀ sign : ℤ) (s : ℕ → ℕ) (c : ℕ × ℕ) :
    ‖sharedShortGatedClassWeight N H b Δ q₁ q₂ r₁ r₂ n₁ t ℓ a b₁ b₂ m₀ sign s c‖ ≤ 1 :=
  finiteClassWeight_norm_le _ _ _
    (fun p hp ↦ sharedShortGatedClassPhase_norm_le b Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ sign s p) c

theorem sharedShortGatedClassWeight_eq (N H : Finset ℕ) (b : PrimitiveBaseGates)
    (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ) [NeZero Δ] [NeZero q₁] [NeZero q₂]
    (ht : 0 < t) (hb : b.period ∣ Δ * q₁ * q₂) (a b₁ b₂ m₀ sign : ℤ) (s : ℕ → ℕ)
    (hgap : ∀ n ∈ N, (n₁ : ℤ) - n = (s n : ℤ) * t) (p : ℕ × ℕ) (hp : p ∈ N ×ˢ H) :
    sharedShortGatedClassWeight N H b Δ q₁ q₂ r₁ r₂ n₁ t ℓ a b₁ b₂ m₀ sign s
      (sharedShortClassIndex (t * ℓ) (Δ * q₁ * q₂) p) =
    sharedShortGatedClassPhase b Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ sign s p := by
  apply finiteClassWeight_eq _ _ _ _ p hp
  intro p hp q hq he
  exact sharedShortGatedClassPhase_congr b Δ q₁ q₂ r₁ r₂ n₁ t ℓ ht hb a b₁ b₂ m₀ sign s p q
    (hgap p.1 (mem_product.mp hp).1) (hgap q.1 (mem_product.mp hq).1) he


attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

theorem actualSharedBaseGates_period {n : ℕ} {A : IntegerTemplate sieveDimension}
    {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ}
    (i z : Dispersion.ActualDensityRoot A e N S T 1) :
    (actualSharedBaseGates i z).period = actualSharedBaseModulus i z := by
  simp only [PrimitiveBaseGates.period, actualSharedBaseGates, Nat.lcm_self]

theorem actualSharedBaseGates_period_dvd_classPeriod {n : ℕ} {A : IntegerTemplate sieveDimension}
    {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ}
    (i z : Dispersion.ActualDensityRoot A e N S T 1) :
    (actualSharedBaseGates i z).period ∣ actualSharedClassPeriod i z := by
  rw [actualSharedBaseGates_period]
  exact (actualSharedBaseModulus_dvd_fixed i z).trans (actualSharedClassPeriod_fixed_dvd i z)

end

end Erdos287.ClassicalDI.SharedShort.Native
