import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualFullData

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

theorem sharedWF_primeSlopes_injective {k : ℕ} (A : IntegerTemplate k) : Function.Injective A.primeSlopes := by
  intro i j hij
  apply A.increasing.injective
  have hi : A.primeSlopes i * A.point i = A.modulus := Nat.div_mul_cancel (A.point_dvd_modulus i)
  have hj : A.primeSlopes j * A.point j = A.modulus := Nat.div_mul_cancel (A.point_dvd_modulus j)
  apply Nat.eq_of_mul_eq_mul_left (A.primeSlopes_pos i)
  rw [hi, hij, hj]

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem actualSharedIntegerMain_ne_zero {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) : actualSharedIntegerMain A e ≠ 0 := by
  intro h
  have hs : A.primeSlopes (e (.inl 1)) = A.primeSlopes (e (.inl 0)) := by
    apply Int.ofNat.inj
    exact sub_eq_zero.mp h
  have he := e.injective (sharedWF_primeSlopes_injective A hs)
  have h10 : (1 : Fin 2) = 0 := Sum.inl.inj he
  have hn : (1 : ℕ) = 0 := congrArg Fin.val h10
  omega

end

end Erdos287.PairPrimeMoment
