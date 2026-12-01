import Erdos287.RootDistributionReduction.CanonicalRootClasses
import Erdos287.RootDistributionReduction.RootPhases

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset

theorem canonicalPrimeResidue_coprime {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux main a : ℕ) [NeZero main]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : main.Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime main) (ha : a ∈ retainedAuxiliaryRoots A e aux) :
    (canonicalPrimeResidue A U e aux main a haux hmain).Coprime
      (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * main)) := by
  classical
  let z := canonicalParameterRoot (preSieveModulus U A.modulus) aux main a (A.primeSlopes (e (.inl 1))) haux hmain
  have hz := canonicalParameterRoot_spec (preSieveModulus U A.modulus) aux main a (A.primeSlopes (e (.inl 1))) haux hmain
  have hcopA : (A.primeForm (e (.inl 0)) z).Coprime (A.primeSlopes (e (.inl 0))) :=
    (A.slope_coprime_of_divisor _ (dvd_refl _)).symm
  have hcopW := A.primeForm_coprime_preSieve_of_modEq hz.1 (e (.inl 0))
  have hprodMod : (∏ l, A.primeForm (e (.inr l)) z) ≡ (∏ l, A.primeForm (e (.inr l)) a) [MOD aux] :=
    Nat.ModEq.prod (fun l hl ↦ (hz.2.1.mul_left (A.primeSlopes (e (.inr l)))).add_right 1)
  have hdivAux : aux ∣ ∏ l, A.primeForm (e (.inr l)) z :=
    (hprodMod.dvd_iff (dvd_refl aux)).mpr (mem_filter.mp ha).2
  have hcopAux : (A.primeForm (e (.inl 0)) z).Coprime aux := by
    have hprod : (∏ l, A.primeForm (e (.inr l)) z).Coprime (A.primeForm (e (.inl 0)) z) := by
      apply Nat.Coprime.prod_left
      intro l hl
      apply A.coordinate_divisors_coprime hz.1 _ (dvd_refl _) (dvd_refl _)
      intro hh
      cases e.injective hh
    exact (hprod.of_dvd_left hdivAux).symm
  have hdivMain : main ∣ A.primeForm (e (.inl 1)) z :=
    (affineZeroResidue_spec (A.primeSlopes (e (.inl 1))) main hslope z).mpr hz.2.2
  have hij : e (.inl 0) ≠ e (.inl 1) := by
    intro hh
    have hfin : (0 : Fin 2) = 1 := Sum.inl.inj (e.injective hh)
    have hv := congrArg Fin.val hfin
    norm_num at hv
  have hcopMain := A.coordinate_divisors_coprime hz.1 hij (dvd_refl (A.primeForm (e (.inl 0)) z)) hdivMain
  exact hcopA.mul_right ((hcopW.mul_right hcopAux).mul_right hcopMain)

theorem canonical_product_class_inverse {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux main a u v : ℕ) [NeZero main]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : main.Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime main) (ha : a ∈ retainedAuxiliaryRoots A e aux) :
    let Q := A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * main)
    (u * v ≡ canonicalPrimeResidue A U e aux main a haux hmain [MOD Q]) ↔
      u.Coprime Q ∧ (v : ZMod Q) = (canonicalPrimeResidue A U e aux main a haux hmain : ZMod Q) * (u : ZMod Q)⁻¹ := by
  dsimp only
  constructor
  · intro hc
    have hu := product_modEq_coprime_left (canonicalPrimeResidue_coprime A U e aux main a haux hmain hslope ha) hc
    exact ⟨hu, (product_modEq_iff_inverse hu).mp hc⟩
  · rintro ⟨hu, hc⟩
    exact (product_modEq_iff_inverse hu).mpr hc

/-- Finite completion with an independent long coefficient; a literal
product-window multiplier may be supplied as part of the finite weight. -/
theorem independent_reciprocal_completion (T : Finset ℕ) (α : ℕ → ℂ)
    (q : ℕ) [NeZero q] (n : ℤ) :
    (∑ u ∈ T, α u * Kloosterman.reciprocalPhase q n (u : ZMod q)) =
      (q : ℂ)⁻¹ * ∑ h : ZMod q,
        (∑ u ∈ T, α u * ZMod.stdAddChar (h * (u : ZMod q))) * Kloosterman.sum q (-h) (n : ZMod q) := by
  classical
  have hk (h : ZMod q) : Kloosterman.completeKloosterman q (-h) n = Kloosterman.sum q (-h) (n : ZMod q) := by
    simpa only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val] using
      (Kloosterman.sum_intCast q (-(h.val : ℤ)) n).symm
  simp_rw [Kloosterman.reciprocalPhase_fourier, hk]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro h hh
  rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro u hu
  ring

end

end Erdos287.PairPrimeMoment
