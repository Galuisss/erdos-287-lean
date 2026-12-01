import Erdos287.RootDistributionReduction.ModerateTypeI.CanonicalPhases
import Erdos287.RootDistributionReduction.PrefixZeroMode.RootRatioClass

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem canonicalPrimeResidue_mul_sifting_slope {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux main a : ℕ) [NeZero main]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : main.Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime main) :
    (A.primeSlopes (e (.inl 1)) : ZMod main) *
      (canonicalPrimeResidue A U e aux main a haux hmain : ZMod main) =
        (A.primeSlopes (e (.inl 1)) : ZMod main) - A.primeSlopes (e (.inl 0)) := by
  rw [canonicalPrimeResidue_mod_main A U e aux main a haux hmain]
  have hu := (ZMod.isUnit_iff_coprime (A.primeSlopes (e (.inl 1))) main).mpr hslope
  calc
    _ = (A.primeSlopes (e (.inl 1)) : ZMod main) -
        (A.primeSlopes (e (.inl 0)) : ZMod main) *
          ((A.primeSlopes (e (.inl 1)) : ZMod main) * (A.primeSlopes (e (.inl 1)) : ZMod main)⁻¹) := by ring
    _ = _ := by rw [ZMod.mul_inv_of_unit _ hu, mul_one]

theorem canonicalPrimeResidue_product_class {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux main a u v : ℕ) [NeZero main]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : main.Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime main) :
    u * v ≡ canonicalPrimeResidue A U e aux main a haux hmain [MOD main] ↔
      (A.primeSlopes (e (.inl 1)) : ZMod main) * u * v =
        (A.primeSlopes (e (.inl 1)) : ZMod main) - A.primeSlopes (e (.inl 0)) := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_mul]
  have he := canonicalPrimeResidue_mul_sifting_slope A U e aux main a haux hmain hslope
  have hu := (ZMod.isUnit_iff_coprime (A.primeSlopes (e (.inl 1))) main).mpr hslope
  constructor
  · intro h
    calc
      _ = (A.primeSlopes (e (.inl 1)) : ZMod main) * ((u : ZMod main) * v) := by ring
      _ = _ := by rw [h, he]
  · intro h
    exact hu.mul_left_cancel (by simpa only [mul_assoc] using h.trans he.symm)

theorem canonicalPrimeResidue_mul_slope_of_dvd {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux main a d : ℕ) [NeZero main]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : main.Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime main) (hd : d ∣ main) :
    (A.primeSlopes (e (.inl 1)) : ZMod d) *
      (canonicalPrimeResidue A U e aux main a haux hmain : ZMod d) =
        (A.primeSlopes (e (.inl 1)) : ZMod d) - A.primeSlopes (e (.inl 0)) := by
  have h := congrArg (ZMod.castHom hd (ZMod d))
    (canonicalPrimeResidue_mul_sifting_slope A U e aux main a haux hmain hslope)
  simpa only [map_mul, map_sub, map_natCast] using h

/-- Both original root labels have one fixed class on every common WF divisor. -/
theorem canonicalPrimeResidue_common_wf_class {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux₁ aux₂ main₁ main₂ a₁ a₂ d : ℕ)
    [NeZero main₁] [NeZero main₂]
    (haux₁ : aux₁.Coprime (preSieveModulus U A.modulus))
    (haux₂ : aux₂.Coprime (preSieveModulus U A.modulus))
    (hmain₁ : main₁.Coprime (preSieveModulus U A.modulus * aux₁))
    (hmain₂ : main₂.Coprime (preSieveModulus U A.modulus * aux₂))
    (hslope₁ : (A.primeSlopes (e (.inl 1))).Coprime main₁)
    (hslope₂ : (A.primeSlopes (e (.inl 1))).Coprime main₂)
    (hd₁ : d ∣ main₁) (hd₂ : d ∣ main₂) :
    canonicalPrimeResidue A U e aux₁ main₁ a₁ haux₁ hmain₁ ≡
      canonicalPrimeResidue A U e aux₂ main₂ a₂ haux₂ hmain₂ [MOD d] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  have hu := (ZMod.isUnit_iff_coprime (A.primeSlopes (e (.inl 1))) d).mpr
    (hslope₁.of_dvd_right hd₁)
  apply hu.mul_left_cancel
  rw [canonicalPrimeResidue_mul_slope_of_dvd A U e aux₁ main₁ a₁ d haux₁ hmain₁ hslope₁ hd₁,
    canonicalPrimeResidue_mul_slope_of_dvd A U e aux₂ main₂ a₂ d haux₂ hmain₂ hslope₂ hd₂]

theorem cross_class_implies_common_short_class (g d c₁ c₂ m n : ℕ)
    (hd : d ∣ g) (hc : c₁.Coprime d) (he : c₁ ≡ c₂ [MOD d])
    (hcross : c₁ * n ≡ c₂ * m [MOD g]) : m ≡ n [MOD d] := by
  have he' := (ZMod.natCast_eq_natCast_iff _ _ d).mpr he
  have hx := (ZMod.natCast_eq_natCast_iff _ _ d).mpr (hcross.of_dvd hd)
  simp only [Nat.cast_mul] at hx
  rw [← he'] at hx
  have hu := (ZMod.isUnit_iff_coprime c₁ d).mpr hc
  exact (ZMod.natCast_eq_natCast_iff _ _ d).mp (hu.mul_left_cancel hx).symm

theorem rootRatioClass_implies_common_short_class (g d c₁ c₂ m n : ℕ)
    (hc₁ : c₁.Coprime g) (hc₂ : c₂.Coprime g) (hd : d ∣ g) (he : c₁ ≡ c₂ [MOD d])
    (hclass : (m : ZMod g) = (rootRatioClass g c₁ c₂ hc₁ hc₂ : ZMod g) * n) :
    m ≡ n [MOD d] := by
  exact cross_class_implies_common_short_class g d c₁ c₂ m n hd (hc₁.of_dvd_right hd) he
    ((rootRatioClass_iff_cross g c₁ c₂ m n hc₁ hc₂).mp hclass)

end

end Erdos287.PairPrimeMoment
