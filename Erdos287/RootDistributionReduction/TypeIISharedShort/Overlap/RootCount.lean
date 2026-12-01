import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.RootGate

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

theorem typeIIShared_root_column_norm_eq_product_count {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (short u v aux r : ℕ) [NeZero (r * short)] (hm : 1 ≤ u * v)
    (haux : aux.Coprime (preSieveModulus U A.modulus)) (haux0 : 0 < aux)
    (hmain : (r * short).Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime (r * short)) :
    let q := A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * (r * short))
    (∑ a ∈ retainedAuxiliaryRoots A e aux,
      if (u : ZMod q) * (v : ZMod q) = (canonicalPrimeResidue A U e aux (r * short) a haux hmain : ZMod q)
      then ‖retainedRootWFWeight A U e lam f aux r haux a‖ else 0) =
      ‖rootColumnCoefficient A U e lam f short u v aux r‖ := by
  dsimp only
  simpa only [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul] using
    typeIIShared_root_column_norm_eq_root_count A U e lam f short u v aux r hm haux haux0 hmain hslope

end
end Erdos287.PairPrimeMoment
