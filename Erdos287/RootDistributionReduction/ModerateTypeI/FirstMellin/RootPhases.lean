import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.OuterClass
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.Rows

namespace Erdos287.PairPrimeMoment

noncomputable section

 theorem canonicalFirstPoissonPhase_scaled_classes {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux a d c r h v : ℕ)
    [NeZero (d ^ 2 * r * c)]
    [NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : (d ^ 2 * r * c).Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime (d ^ 2 * r * c))
    (hF : (d ^ 2 * r * c).Coprime
      (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)) (ε : ℤ)
    (α β : ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux))
    (hr : (r : ZMod _) = α) (hh : (h : ZMod _) = β) :
    Kloosterman.reciprocalPhase ((d ^ 2 * r * c) *
        (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux))
      ((ε * (h : ℤ)) *
        (canonicalPrimeResidue A U e aux (d ^ 2 * r * c) a haux hmain : ℤ))
      (v : ZMod ((d ^ 2 * r * c) *
        (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux))) =
      if v.Coprime (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux) then
        typeIFirstPrincipalPhase d c
          (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
          (A.primeSlopes (e (.inl 1)) *
            (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux) * v) r h *
          typeIFirstOuterClassPhase A U e aux a haux d c v ε α β
      else 0 := by
  rw [canonicalFirstPoissonPhase_split_all_v A U e aux (d ^ 2 * r * c) a _ v
    haux hmain hslope hF]
  split_ifs with hv
  · rw [canonicalOuterPoissonPhase_scaled_classes A U e aux a d c r h v haux hmain ε α β hr hh]
    congr 1
    have hq : 0 < d ^ 2 * r * c := NeZero.pos _
    rw [typeIFirstPrincipalPhase, dif_pos hq]
    congr 1
    ring
  · rfl

end

end Erdos287.PairPrimeMoment
