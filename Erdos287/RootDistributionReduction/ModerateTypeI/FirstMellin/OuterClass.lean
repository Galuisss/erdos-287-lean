import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.PhaseAllV

namespace Erdos287.PairPrimeMoment

noncomputable section

 def typeIFirstOuterClassPhase {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux a : ℕ)
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    [NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)]
    (d c v : ℕ) (ε : ℤ)
    (α β : ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)) : ℂ :=
  ZMod.stdAddChar ((ε : ZMod _) * β *
    (canonicalPrimeResidue A U e aux 1 a haux (Nat.coprime_one_left _) : ZMod _) *
    ((d : ZMod _) ^ 2 * α * (c : ZMod _))⁻¹ * (v : ZMod _)⁻¹)

 theorem typeIFirstOuterClassPhase_norm {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux a : ℕ)
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    [NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)]
    (d c v : ℕ) (ε : ℤ) (α β : ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)) :
    ‖typeIFirstOuterClassPhase A U e aux a haux d c v ε α β‖ = 1 :=
  Kloosterman.stdAddChar_norm _

 theorem canonicalOuterPoissonPhase_scaled_classes {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux a d c r h v : ℕ)
    [NeZero (d ^ 2 * r * c)]
    [NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : (d ^ 2 * r * c).Coprime (preSieveModulus U A.modulus * aux)) (ε : ℤ)
    (α β : ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux))
    (hr : (r : ZMod _) = α) (hh : (h : ZMod _) = β) :
    ZMod.stdAddChar (((ε * (h : ℤ) : ℤ) : ZMod _) *
      (canonicalPrimeResidue A U e aux (d ^ 2 * r * c) a haux hmain :
        ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)) *
      ((d ^ 2 * r * c : ℕ) : ZMod _)⁻¹ * (v : ZMod _)⁻¹) =
      typeIFirstOuterClassPhase A U e aux a haux d c v ε α β := by
  have hm : ((d ^ 2 * r * c : ℕ) : ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)) =
      (d : ZMod _) ^ 2 * α * (c : ZMod _) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hr]
  have hf : ((ε * (h : ℤ) : ℤ) : ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)) =
      (ε : ZMod _) * β := by rw [Int.cast_mul, Int.cast_natCast, hh]
  rw [canonicalPrimeResidue_fixed_aux_invariant A U e aux (d ^ 2 * r * c) 1 a haux hmain
    (Nat.coprime_one_left _), hm, hf]
  rfl

end

end Erdos287.PairPrimeMoment
