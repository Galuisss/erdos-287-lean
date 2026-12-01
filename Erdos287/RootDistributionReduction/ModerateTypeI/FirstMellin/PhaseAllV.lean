import Erdos287.RootDistributionReduction.ModerateTypeI.FirstPhaseSplit

namespace Erdos287.PairPrimeMoment

noncomputable section

 theorem canonicalFirstPoissonPhase_split_all_v {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux main a F v : ℕ) [NeZero main] [NeZero F]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : main.Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime main) (hF : main.Coprime F) (h : ℤ) :
    Kloosterman.reciprocalPhase (main * F)
      (h * (canonicalPrimeResidue A U e aux main a haux hmain : ℤ)) (v : ZMod (main * F)) =
      if v.Coprime F then
        Kloosterman.reciprocalPhase main (h * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
          ((A.primeSlopes (e (.inl 1)) * F * v : ℕ) : ZMod main) *
        ZMod.stdAddChar ((h : ZMod F) * (canonicalPrimeResidue A U e aux main a haux hmain : ZMod F) *
          (main : ZMod F)⁻¹ * (v : ZMod F)⁻¹)
      else 0 := by
  classical
  by_cases hvF : v.Coprime F
  · rw [ite_eq_left hvF]
    by_cases hvm : v.Coprime main
    · exact canonicalFirstPoissonPhase_split A U e aux main a F v haux hmain hslope hF
        ((Nat.coprime_mul_iff_right).mpr ⟨hvm, hvF⟩) h
    · have hvQ : ¬ IsUnit (v : ZMod (main * F)) := by
        intro hv
        exact hvm (((ZMod.isUnit_iff_coprime _ _).mp hv).of_dvd_right (dvd_mul_right main F))
      have hprod : ¬ IsUnit ((A.primeSlopes (e (.inl 1)) * F * v : ℕ) : ZMod main) := by
        intro hv
        exact hvm ((Nat.coprime_mul_iff_left.mp ((ZMod.isUnit_iff_coprime _ _).mp hv)).2)
      simp only [Kloosterman.reciprocalPhase, ite_eq_right hvQ, ite_eq_right hprod, zero_mul]
  · rw [ite_eq_right hvF]
    have hvQ : ¬ IsUnit (v : ZMod (main * F)) := by
      intro hv
      exact hvF (((ZMod.isUnit_iff_coprime _ _).mp hv).of_dvd_right (dvd_mul_left F main))
    exact ite_eq_right hvQ

end

end Erdos287.PairPrimeMoment
