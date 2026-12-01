import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.CanonicalAtom

namespace Erdos287.PairPrimeMoment

noncomputable section

 theorem typeIFirstCanonicalFourierAtom_main_congr {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux main main' a : ℕ) [NeZero main] [NeZero main']
    [NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)]
    (he : main = main') (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hm : main.Coprime (preSieveModulus U A.modulus * aux))
    (hm' : main'.Coprime (preSieveModulus U A.modulus * aux))
    (order : ℕ) (M τ : ℝ) (h : ℤ) (v : ℕ) :
    typeIFirstCanonicalFourierAtom A U e aux main a haux hm order M τ h v =
      typeIFirstCanonicalFourierAtom A U e aux main' a haux hm' order M τ h v := by
  subst main'
  rfl

end

end Erdos287.PairPrimeMoment
