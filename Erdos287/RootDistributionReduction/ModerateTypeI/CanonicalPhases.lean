import Erdos287.RootDistributionReduction.ModerateTypeI.Poisson
import Erdos287.Kloosterman.CRT

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment

theorem canonicalPrimeResidue_mod_main {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux main a : ℕ) [NeZero main]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : main.Coprime (preSieveModulus U A.modulus * aux)) :
    (canonicalPrimeResidue A U e aux main a haux hmain : ZMod main) =
      1 - (A.primeSlopes (e (.inl 0)) : ZMod main) *
        (A.primeSlopes (e (.inl 1)) : ZMod main)⁻¹ := by
  have hs := (canonicalParameterRoot_spec (preSieveModulus U A.modulus) aux main a
    (A.primeSlopes (e (.inl 1))) haux hmain).2.2
  have hz := (ZMod.natCast_eq_natCast_iff _ _ main).mpr hs
  simp only [affineZeroResidue, ZMod.natCast_zmod_val] at hz
  simp only [IntegerTemplate.primeSlopes] at hz
  simp only [canonicalPrimeResidue, IntegerTemplate.primeForm, IntegerTemplate.primeSlopes, Nat.cast_add,
    Nat.cast_mul, Nat.cast_one]
  rw [hz]
  ring

theorem canonicalPrimeResidue_mod_aux {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux main a : ℕ) [NeZero main]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : main.Coprime (preSieveModulus U A.modulus * aux)) :
    canonicalPrimeResidue A U e aux main a haux hmain ≡
      A.primeForm (e (.inl 0)) a [MOD aux] := by
  exact ((canonicalParameterRoot_spec (preSieveModulus U A.modulus) aux main a
    (A.primeSlopes (e (.inl 1))) haux hmain).2.1.mul_left
      (A.primeSlopes (e (.inl 0)))).add_right 1

theorem canonicalPrimeResidue_mod_fixed {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux main a : ℕ) [NeZero main]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : main.Coprime (preSieveModulus U A.modulus * aux)) :
    canonicalPrimeResidue A U e aux main a haux hmain ≡ 1
      [MOD A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus] := by
  have hs := ((canonicalParameterRoot_spec (preSieveModulus U A.modulus) aux main a
    (A.primeSlopes (e (.inl 1))) haux hmain).1.mul_left'
      (A.primeSlopes (e (.inl 0)))).add_right 1
  simpa only [canonicalPrimeResidue, IntegerTemplate.primeForm, IntegerTemplate.primeSlopes,
    mul_zero, zero_add] using hs

theorem slope_coprime_of_coprime_preSieve {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (i : Fin k) {q : ℕ} (hq : q.Coprime (preSieveModulus U A.modulus)) :
    (A.primeSlopes i).Coprime q := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpq
  have hpW := slope_prime_dvd_preSieve A U i hp hpa
  exact hp.not_dvd_one (hq.gcd_eq_one ▸ Nat.dvd_gcd hpq hpW)

/-- The exact Bezout inverses in the first Poisson phase. -/
theorem reciprocalPhase_coprime_product (m n : ℕ) [NeZero m] [NeZero n]
    (hmn : m.Coprime n) (d : ℤ) (v : ℕ) (hv : v.Coprime (m * n)) :
    Kloosterman.reciprocalPhase (m * n) d (v : ZMod (m * n)) =
      Kloosterman.reciprocalPhase m (d * m.gcdB n) (v : ZMod m) *
        Kloosterman.reciprocalPhase n (d * m.gcdA n) (v : ZMod n) := by
  classical
  have hv₀ := (ZMod.isUnit_iff_coprime v (m * n)).mpr hv
  have hv₁ := (ZMod.isUnit_iff_coprime v m).mpr (hv.of_dvd_right (dvd_mul_right m n))
  have hv₂ := (ZMod.isUnit_iff_coprime v n).mpr (hv.of_dvd_right (dvd_mul_left n m))
  let f : ZMod (m * n) →+* ZMod m := (RingHom.fst _ _).comp (ZMod.chineseRemainder hmn).toRingHom
  let g : ZMod (m * n) →+* ZMod n := (RingHom.snd _ _).comp (ZMod.chineseRemainder hmn).toRingHom
  have hfi : f ((v : ZMod (m * n))⁻¹) = (v : ZMod m)⁻¹ := by
    rw [Kloosterman.zmod_map_inv_of_isUnit f hv₀, map_natCast]
  have hgi : g ((v : ZMod (m * n))⁻¹) = (v : ZMod n)⁻¹ := by
    rw [Kloosterman.zmod_map_inv_of_isUnit g hv₀, map_natCast]
  simp only [Kloosterman.reciprocalPhase, hv₀, hv₁, hv₂, ite_true]
  rw [Kloosterman.stdAddChar_crt m n hmn]
  have hf : (ZMod.chineseRemainder hmn ((d : ZMod (m * n)) * (v : ZMod (m * n))⁻¹)).1 =
      (d : ZMod m) * (v : ZMod m)⁻¹ := by
    change f ((d : ZMod (m * n)) * (v : ZMod (m * n))⁻¹) = _
    rw [map_mul, map_intCast, hfi]
  have hg : (ZMod.chineseRemainder hmn ((d : ZMod (m * n)) * (v : ZMod (m * n))⁻¹)).2 =
      (d : ZMod n) * (v : ZMod n)⁻¹ := by
    change g ((d : ZMod (m * n)) * (v : ZMod (m * n))⁻¹) = _
    rw [map_mul, map_intCast, hgi]
  rw [hf, hg]
  simp only [Int.cast_mul]
  congr 1 <;> congr 1 <;> ring

end

end Erdos287.PairPrimeMoment
