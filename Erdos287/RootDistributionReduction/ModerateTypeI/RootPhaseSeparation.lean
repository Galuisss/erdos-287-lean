import Erdos287.RootDistributionReduction.ModerateTypeI.CanonicalPhases

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment

theorem canonicalPrimeResidue_fixed_aux_invariant {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux main₁ main₂ a : ℕ) [NeZero main₁] [NeZero main₂]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain₁ : main₁.Coprime (preSieveModulus U A.modulus * aux))
    (hmain₂ : main₂.Coprime (preSieveModulus U A.modulus * aux)) :
    (canonicalPrimeResidue A U e aux main₁ a haux hmain₁ :
      ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)) =
    (canonicalPrimeResidue A U e aux main₂ a haux hmain₂ :
      ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)) := by
  have hcop : (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus).Coprime aux :=
    (slope_coprime_of_coprime_preSieve A U _ haux).mul_left haux.symm
  have hfixed := (canonicalPrimeResidue_mod_fixed A U e aux main₁ a haux hmain₁).trans
    (canonicalPrimeResidue_mod_fixed A U e aux main₂ a haux hmain₂).symm
  have hroot := (canonicalPrimeResidue_mod_aux A U e aux main₁ a haux hmain₁).trans
    (canonicalPrimeResidue_mod_aux A U e aux main₂ a haux hmain₂).symm
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hfixed, hroot⟩)

/-- The auxiliary and fixed-root part is constant after the original modulus/frequency classes are fixed. -/
theorem canonicalOuterPoissonPhase_congr {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux main₁ main₂ a v : ℕ) [NeZero main₁] [NeZero main₂]
    [NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain₁ : main₁.Coprime (preSieveModulus U A.modulus * aux))
    (hmain₂ : main₂.Coprime (preSieveModulus U A.modulus * aux)) (h₁ h₂ : ℤ)
    (hmod : (main₁ : ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)) = main₂)
    (hfreq : (h₁ : ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)) = h₂) :
    ZMod.stdAddChar ((h₁ : ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)) *
      (canonicalPrimeResidue A U e aux main₁ a haux hmain₁ : ZMod _) * (main₁ : ZMod _)⁻¹ * (v : ZMod _)⁻¹) =
    ZMod.stdAddChar ((h₂ : ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)) *
      (canonicalPrimeResidue A U e aux main₂ a haux hmain₂ : ZMod _) * (main₂ : ZMod _)⁻¹ * (v : ZMod _)⁻¹) := by
  rw [canonicalPrimeResidue_fixed_aux_invariant A U e aux main₁ main₂ a haux hmain₁ hmain₂,
    hmod, hfreq]

theorem zmod_inv_mul_of_units (q : ℕ) (a b : ZMod q) (ha : IsUnit a) (hb : IsUnit b) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  rw [← Units.val_mul, ZMod.inv_coe_unit]
  simp only [mul_inv_rev, Units.val_mul, ZMod.inv_coe_unit]
  ring

theorem zmod_bezout_inverse (m n : ℕ) (h : m.Coprime n) :
    (m.gcdB n : ZMod m) = (n : ZMod m)⁻¹ := by
  have hu := (ZMod.isUnit_iff_coprime n m).mpr h.symm
  have he : (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n = 1 := by
    have hh := Nat.gcd_eq_gcd_ab m n
    rw [h.gcd_eq_one] at hh
    exact_mod_cast hh.symm
  have hz := congrArg (fun t : ℤ ↦ (t : ZMod m)) he
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, zero_add, Int.cast_one] at hz
  have hi := congrArg (fun t : ZMod m ↦ (n : ZMod m)⁻¹ * t) hz
  simpa only [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul, mul_one] using hi

theorem canonicalPrimaryPoissonPhase {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux main a F v : ℕ) [NeZero main]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : main.Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime main) (hF : main.Coprime F)
    (hv : v.Coprime main) (h : ℤ) :
    ZMod.stdAddChar ((main.gcdB F : ZMod main) * (h : ZMod main) *
      (canonicalPrimeResidue A U e aux main a haux hmain : ZMod main) * (v : ZMod main)⁻¹) =
      Kloosterman.reciprocalPhase main (h * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
        ((A.primeSlopes (e (.inl 1)) * F * v : ℕ) : ZMod main) := by
  have hA := (ZMod.isUnit_iff_coprime _ _).mpr hslope
  have hFU := (ZMod.isUnit_iff_coprime _ _).mpr hF.symm
  have hvU := (ZMod.isUnit_iff_coprime _ _).mpr hv
  have hpU : IsUnit ((A.primeSlopes (e (.inl 1)) * F * v : ℕ) : ZMod main) := by
    simpa only [Nat.cast_mul] using (hA.mul hFU).mul hvU
  rw [zmod_bezout_inverse main F hF, canonicalPrimeResidue_mod_main,
    Kloosterman.reciprocalPhase, ite_eq_left hpU]
  simp only [Nat.cast_mul, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  rw [zmod_inv_mul_of_units main _ _ (hA.mul hFU) hvU,
    zmod_inv_mul_of_units main _ _ hA hFU]
  congr 1
  have hcancel := ZMod.mul_inv_of_unit (A.primeSlopes (e (.inl 1)) : ZMod main) hA
  linear_combination
    -(h : ZMod main) * (F : ZMod main)⁻¹ * (v : ZMod main)⁻¹ * hcancel

end

end Erdos287.PairPrimeMoment
