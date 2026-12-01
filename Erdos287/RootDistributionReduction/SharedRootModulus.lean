import Erdos287.RootDistributionReduction.DoubleRootCRT
import Erdos287.RootDistributionReduction.DoubleRootModuli

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

/-- The auxiliary root and the long WF divisor disappear modulo the fixed
template, pre-sieve and short-variable part of the prime modulus. -/
theorem canonicalPrimeResidue_shared_class {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux₁ aux₂ r₁ r₂ short a₁ a₂ : ℕ)
    [NeZero short] [NeZero (r₁ * short)] [NeZero (r₂ * short)]
    (haux₁ : aux₁.Coprime (preSieveModulus U A.modulus))
    (haux₂ : aux₂.Coprime (preSieveModulus U A.modulus))
    (hmain₁ : (r₁ * short).Coprime (preSieveModulus U A.modulus * aux₁))
    (hmain₂ : (r₂ * short).Coprime (preSieveModulus U A.modulus * aux₂))
    (hslope₁ : (A.primeSlopes (e (.inl 1))).Coprime (r₁ * short))
    (hslope₂ : (A.primeSlopes (e (.inl 1))).Coprime (r₂ * short)) :
    canonicalPrimeResidue A U e aux₁ (r₁ * short) a₁ haux₁ hmain₁ ≡
      canonicalPrimeResidue A U e aux₂ (r₂ * short) a₂ haux₂ hmain₂
        [MOD A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * short)] := by
  let W := preSieveModulus U A.modulus
  let slope := A.primeSlopes (e (.inl 1))
  let z₁ := canonicalParameterRoot W aux₁ (r₁ * short) a₁ slope haux₁ hmain₁
  let z₂ := canonicalParameterRoot W aux₂ (r₂ * short) a₂ slope haux₂ hmain₂
  have hz₁ := canonicalParameterRoot_spec W aux₁ (r₁ * short) a₁ slope haux₁ hmain₁
  have hz₂ := canonicalParameterRoot_spec W aux₂ (r₂ * short) a₂ slope haux₂ hmain₂
  have hs₁ : short ∣ r₁ * short := dvd_mul_left short r₁
  have hs₂ : short ∣ r₂ * short := dvd_mul_left short r₂
  have hscop : short.Coprime W :=
    (hmain₁.of_dvd_left hs₁).of_dvd_right (dvd_mul_right W aux₁)
  have hAs : slope.Coprime short := hslope₁.of_dvd_right hs₁
  have hdiv₁ : short ∣ slope * z₁ + 1 := hs₁.trans ((affineZeroResidue_spec slope (r₁ * short) hslope₁ z₁).mpr hz₁.2.2)
  have hdiv₂ : short ∣ slope * z₂ + 1 := hs₂.trans ((affineZeroResidue_spec slope (r₂ * short) hslope₂ z₂).mpr hz₂.2.2)
  have hshort : z₁ ≡ z₂ [MOD short] :=
    ((affineZeroResidue_spec slope short hAs z₁).mp hdiv₁).trans
      ((affineZeroResidue_spec slope short hAs z₂).mp hdiv₂).symm
  have hW : z₁ ≡ z₂ [MOD W] := hz₁.1.trans hz₂.1.symm
  have hz : z₁ ≡ z₂ [MOD W * short] := (Nat.modEq_and_modEq_iff_modEq_mul hscop.symm).mp ⟨hW, hshort⟩
  exact (affine_modEq_iff (A.primeSlopes (e (.inl 0))) (W * short) z₁ z₂
    (A.primeSlopes_pos (e (.inl 0)))).mpr hz

theorem longInverseResidue_spec (q c v : ℕ) [NeZero q] (hc : c.Coprime q) (hv : v.Coprime q) :
    longInverseResidue q c v * v ≡ c [MOD q] := by
  have heq := (int_product_long_residue q c v hc (longInverseResidue q c v)).mpr ⟨hv, Int.ModEq.refl _⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
  simpa only [Nat.cast_mul, Int.cast_natCast] using heq

theorem longInverseResidue_coprime (q c v : ℕ) [NeZero q] (hc : c.Coprime q) (hv : v.Coprime q) :
    (longInverseResidue q c v).Coprime q :=
  product_modEq_coprime_left hc (longInverseResidue_spec q c v hc hv)

/-- The gcd compatibility of the long residues forces the two short variables
into one residue class modulo every shared part of the prime moduli. -/
theorem compatible_inverse_short_class (q₁ q₂ c₁ c₂ v₁ v₂ B : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) (hv₁ : v₁.Coprime q₁) (hv₂ : v₂.Coprime q₂)
    (hB₁ : B ∣ q₁) (hB₂ : B ∣ q₂) (hc : c₁ ≡ c₂ [MOD B])
    (hcompat : longInverseResidue q₁ c₁ v₁ ≡ longInverseResidue q₂ c₂ v₂ [MOD Nat.gcd q₁ q₂]) :
    v₁ ≡ v₂ [MOD B] := by
  let a₁ := longInverseResidue q₁ c₁ v₁
  let a₂ := longInverseResidue q₂ c₂ v₂
  have ha : a₁ ≡ a₂ [MOD B] := hcompat.of_dvd (Nat.dvd_gcd hB₁ hB₂)
  have h₁ : a₁ * v₁ ≡ c₁ [MOD B] := (longInverseResidue_spec q₁ c₁ v₁ hc₁ hv₁).of_dvd hB₁
  have h₂ : a₂ * v₂ ≡ c₂ [MOD B] := (longInverseResidue_spec q₂ c₂ v₂ hc₂ hv₂).of_dvd hB₂
  have heq : a₁ * v₁ ≡ a₁ * v₂ [MOD B] := h₁.trans (hc.trans (h₂.symm.trans (ha.symm.mul_right v₂)))
  exact Nat.ModEq.cancel_left_of_coprime ((longInverseResidue_coprime q₁ c₁ v₁ hc₁ hv₁).of_dvd_right hB₁).symm heq

/-- In the actual prime moduli the common class is modulo `Aᵢ W s`. -/
theorem canonical_compatible_short_class {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux₁ aux₂ r₁ r₂ short a₁ a₂ v₁ v₂ : ℕ)
    [NeZero short] [NeZero (r₁ * short)] [NeZero (r₂ * short)]
    (haux₁ : aux₁.Coprime (preSieveModulus U A.modulus))
    (haux₂ : aux₂.Coprime (preSieveModulus U A.modulus))
    (hmain₁ : (r₁ * short).Coprime (preSieveModulus U A.modulus * aux₁))
    (hmain₂ : (r₂ * short).Coprime (preSieveModulus U A.modulus * aux₂))
    (hslope₁ : (A.primeSlopes (e (.inl 1))).Coprime (r₁ * short))
    (hslope₂ : (A.primeSlopes (e (.inl 1))).Coprime (r₂ * short))
    (ha₁ : a₁ ∈ retainedAuxiliaryRoots A e aux₁) (ha₂ : a₂ ∈ retainedAuxiliaryRoots A e aux₂)
    [NeZero (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₁ * (r₁ * short)))]
    [NeZero (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₂ * (r₂ * short)))]
    (hv₁ : v₁.Coprime (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₁ * (r₁ * short))))
    (hv₂ : v₂.Coprime (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₂ * (r₂ * short))))
    (hcompat :
      longInverseResidue (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₁ * (r₁ * short)))
          (canonicalPrimeResidue A U e aux₁ (r₁ * short) a₁ haux₁ hmain₁) v₁ ≡
      longInverseResidue (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₂ * (r₂ * short)))
          (canonicalPrimeResidue A U e aux₂ (r₂ * short) a₂ haux₂ hmain₂) v₂
      [MOD Nat.gcd
        (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₁ * (r₁ * short)))
        (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₂ * (r₂ * short)))]) :
    v₁ ≡ v₂ [MOD A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * short] := by
  have hdiv₁ : A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * short ∣
      A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₁ * (r₁ * short)) := by
    rw [canonical_modulus_shared_factor]
    exact dvd_mul_right _ _
  have hdiv₂ : A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * short ∣
      A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₂ * (r₂ * short)) := by
    rw [canonical_modulus_shared_factor]
    exact dvd_mul_right _ _
  have hc := canonicalPrimeResidue_shared_class A U e aux₁ aux₂ r₁ r₂ short a₁ a₂
    haux₁ haux₂ hmain₁ hmain₂ hslope₁ hslope₂
  rw [← mul_assoc] at hc
  exact compatible_inverse_short_class _ _ _ _ v₁ v₂ _
    (canonicalPrimeResidue_coprime A U e aux₁ (r₁ * short) a₁ haux₁ hmain₁ hslope₁ ha₁)
    (canonicalPrimeResidue_coprime A U e aux₂ (r₂ * short) a₂ haux₂ hmain₂ hslope₂ ha₂)
    hv₁ hv₂ hdiv₁ hdiv₂ hc hcompat

end

end Erdos287.PairPrimeMoment
