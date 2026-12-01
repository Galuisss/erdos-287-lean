import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.SquareCount

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

theorem rootColumnCoefficient_main_divides_affine {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (s m aux r : ℕ) (hc : rootColumnCoefficient A U e lam f s m 1 aux r ≠ 0) :
    ((r * s : ℕ) : ℤ) ∣ primeVariableValue A (e (.inl 0)) (e (.inl 1)) m := by
  obtain ⟨p, hp⟩ := (rootColumnCoefficient_support A U e lam f s m 1 aux r hc).1
  have hh := (mem_retainedCRTLabelFiber A U e lam.support (r * s) (m * 1) aux p).mp hp
  have he := root_product_congruence_fixed A U (e (.inl 0)) (e (.inl 1))
    (extendDivisor e p.1) (extendDivisor e p.2) (r * s) m 1 hh.2.2.2.1 hh.2.2.2.2
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp only [Nat.cast_mul, Nat.cast_one, mul_one] at he
  simp only [primeVariableValue, primeVariableIntercept, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  simp only [templateRootDifference, Int.cast_sub, Int.cast_natCast] at he
  rw [he]
  ring

theorem rootColumnCoefficient_large_common_divisor_mem_tail {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (Y K D s m aux r d : ℕ) (hm : m ∈ Icc 1 Y) (hd : d ∈ Ioc K D)
    (hdr : d ∣ r) (hds : d ∣ s) (hc : rootColumnCoefficient A U e lam f s m 1 aux r ≠ 0) :
    m ∈ affineSquareDivisorTail Y (A.primeSlopes (e (.inl 1)))
      (templateRootDifference A (e (.inl 0)) (e (.inl 1))) K D := by
  classical
  have hdata := rootColumnCoefficient_canonical_data A U e lam f s m 1 aux r
    (by simpa only [mul_one] using (mem_Icc.mp hm).1) hc
  have hB : (A.primeSlopes (e (.inl 1))).Coprime d :=
    hdata.2.2.2.2.of_dvd_right (hdr.trans (dvd_mul_right _ _))
  have hdmain : d ^ 2 ∣ r * s := by simpa only [pow_two] using Nat.mul_dvd_mul hdr hds
  have haff := rootColumnCoefficient_main_divides_affine A U e lam f s m aux r hc
  have hdiv : ((d ^ 2 : ℕ) : ℤ) ∣ primeVariableValue A (e (.inl 0)) (e (.inl 1)) m :=
    (Int.natCast_dvd.mpr hdmain).trans haff
  have he : primeVariableValue A (e (.inl 0)) (e (.inl 1)) m =
      (A.primeSlopes (e (.inl 1)) : ℤ) * m -
        templateRootDifference A (e (.inl 0)) (e (.inl 1)) := by
    unfold primeVariableValue primeVariableIntercept templateRootDifference
    ring
  rw [he] at hdiv
  exact mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨hd, hB⟩, mem_filter.mpr ⟨hm, hdiv⟩⟩

end

end Erdos287.PairPrimeMoment
