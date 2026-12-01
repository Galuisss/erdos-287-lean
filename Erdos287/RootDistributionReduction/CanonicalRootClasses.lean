import Erdos287.RootDistributionReduction.CRTLabelSeparation
import Erdos287.RootDistributionReduction.TypeIIFixedArithmetic

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset

/-- The marked-coordinate product gives the literal prime-variable modulus. -/
theorem retained_sifting_lcm_product {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (d f : Fin n → ℕ) (main : ℕ) :
    (∏ i, Nat.lcm (addSiftingDivisor (extendDivisor e d) (e (.inl 1)) main i) (extendDivisor e f i)) =
      main * ∏ l, Nat.lcm (d l) (f l) := by
  classical
  have hij : e (.inl 0) ≠ e (.inl 1) := by
    intro hh
    have hh' : (0 : Fin 2) = 1 := Sum.inl.inj (e.injective hh)
    have hv := congrArg Fin.val hh'
    norm_num at hv
  have hret (l : Fin n) : e (.inr l) ≠ e (.inl 1) := by intro hh; cases e.injective hh
  rw [← e.prod_comp, Fintype.prod_sum_type, Fin.prod_univ_two]
  simp only [addSiftingDivisor, Function.update_of_ne hij, Function.update_self, extendDivisor_marked,
    Nat.lcm_self, Nat.lcm_one_left, Nat.lcm_one_right, one_mul, Function.update_of_ne (hret _), extendDivisor_retained]

theorem retained_primeModulus {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (d f : Fin n → ℕ) (main : ℕ) :
    primeModulus A U (e (.inl 0)) (addSiftingDivisor (extendDivisor e d) (e (.inl 1)) main) (extendDivisor e f) =
      A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * (main * ∏ l, Nat.lcm (d l) (f l))) := by
  unfold primeModulus divisorModulus
  rw [retained_sifting_lcm_product]

def affineZeroResidue (a q : ℕ) [NeZero q] : ℕ := (-((a : ZMod q)⁻¹)).val

theorem affineZeroResidue_spec (a q : ℕ) [NeZero q] (ha : a.Coprime q) (n : ℕ) :
    q ∣ a * n + 1 ↔ n ≡ affineZeroResidue a q [MOD q] := by
  have hunit := (ZMod.isUnit_iff_coprime a q).mpr ha
  rw [← ZMod.natCast_eq_zero_iff (a * n + 1) q, ← ZMod.natCast_eq_natCast_iff n (affineZeroResidue a q) q]
  simp only [affineZeroResidue, ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  constructor
  · intro h
    have hh := congrArg (fun z : ZMod q ↦ (a : ZMod q)⁻¹ * z) h
    simp only [mul_add, ← mul_assoc, ZMod.inv_mul_of_unit _ hunit, one_mul, mul_one, mul_zero] at hh
    exact eq_neg_of_add_eq_zero_left hh
  · intro h
    rw [h, mul_neg, ZMod.mul_inv_of_unit _ hunit, neg_add_cancel]

/-- The residue is determined only by the auxiliary root, the combined WF
modulus and the fixed template; no BFM divisor tuple occurs in it. -/
def canonicalParameterRoot (W aux main a slope : ℕ) [NeZero main]
    (haux : aux.Coprime W) (hmain : main.Coprime (W * aux)) : ℕ :=
  (Nat.chineseRemainder hmain (affineZeroResidue slope main) (Nat.chineseRemainder haux a 0).val).val

theorem canonicalParameterRoot_spec (W aux main a slope : ℕ) [NeZero main]
    (haux : aux.Coprime W) (hmain : main.Coprime (W * aux)) :
    canonicalParameterRoot W aux main a slope haux hmain ≡ 0 [MOD W] ∧
      canonicalParameterRoot W aux main a slope haux hmain ≡ a [MOD aux] ∧
      canonicalParameterRoot W aux main a slope haux hmain ≡ affineZeroResidue slope main [MOD main] := by
  have ho := (Nat.chineseRemainder hmain (affineZeroResidue slope main) (Nat.chineseRemainder haux a 0).val).property
  have hi := (Nat.chineseRemainder haux a 0).property
  exact ⟨(ho.2.of_dvd (dvd_mul_right W aux)).trans hi.2,
    (ho.2.of_dvd (dvd_mul_left aux W)).trans hi.1, ho.1⟩

theorem canonicalParameterRoot_class (W aux main a slope z : ℕ) [NeZero main]
    (haux : aux.Coprime W) (hmain : main.Coprime (W * aux)) (hslope : slope.Coprime main) :
    (z ≡ 0 [MOD W] ∧ z ≡ a [MOD aux] ∧ main ∣ slope * z + 1) ↔
      z ≡ canonicalParameterRoot W aux main a slope haux hmain [MOD W * aux * main] := by
  have hs := canonicalParameterRoot_spec W aux main a slope haux hmain
  have hW : (z ≡ 0 [MOD W]) ↔ z ≡ canonicalParameterRoot W aux main a slope haux hmain [MOD W] :=
    ⟨fun h ↦ h.trans hs.1.symm, fun h ↦ h.trans hs.1⟩
  have hq : (z ≡ a [MOD aux]) ↔ z ≡ canonicalParameterRoot W aux main a slope haux hmain [MOD aux] :=
    ⟨fun h ↦ h.trans hs.2.1.symm, fun h ↦ h.trans hs.2.1⟩
  have hm : main ∣ slope * z + 1 ↔ z ≡ canonicalParameterRoot W aux main a slope haux hmain [MOD main] :=
    (affineZeroResidue_spec slope main hslope z).trans ⟨fun h ↦ h.trans hs.2.2.symm, fun h ↦ h.trans hs.2.2⟩
  rw [hW, hq, hm, ← and_assoc, Nat.modEq_and_modEq_iff_modEq_mul haux.symm,
    Nat.modEq_and_modEq_iff_modEq_mul hmain.symm]

def canonicalPrimeResidue {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux main a : ℕ) [NeZero main]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : main.Coprime (preSieveModulus U A.modulus * aux)) : ℕ :=
  A.primeForm (e (.inl 0)) (canonicalParameterRoot (preSieveModulus U A.modulus) aux main a
    (A.primeSlopes (e (.inl 1))) haux hmain)

theorem canonicalPrimeResidue_at_form {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux main a z : ℕ) [NeZero main]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : main.Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime main) :
    (z ≡ 0 [MOD preSieveModulus U A.modulus] ∧ z ≡ a [MOD aux] ∧ main ∣ A.primeForm (e (.inl 1)) z) ↔
      A.primeForm (e (.inl 0)) z ≡ canonicalPrimeResidue A U e aux main a haux hmain
        [MOD A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * main)] := by
  exact (canonicalParameterRoot_class (preSieveModulus U A.modulus) aux main a (A.primeSlopes (e (.inl 1))) z haux hmain hslope).trans
    (affine_modEq_iff (A.primeSlopes (e (.inl 0))) (preSieveModulus U A.modulus * aux * main) z
      (canonicalParameterRoot (preSieveModulus U A.modulus) aux main a (A.primeSlopes (e (.inl 1))) haux hmain)
      (A.primeSlopes_pos (e (.inl 0)))).symm

/-- Affine reconstruction at an arbitrary concrete modulus. -/
theorem primeClassParameter_reconstruction_at_modulus {k : ℕ} (A : IntegerTemplate k) (i : Fin k)
    (Q r m : ℕ) (hm : 1 ≤ m)
    (hclass : m ≡ A.primeForm i r [MOD A.primeSlopes i * Q]) :
    A.primeForm i (primeClassParameter A i m) = m ∧ primeClassParameter A i m ≡ r [MOD Q] := by
  have hmod := hclass.of_dvd (dvd_mul_right (A.primeSlopes i) Q)
  have hform : A.primeForm i r ≡ 1 [MOD A.primeSlopes i] :=
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (A.primeSlopes i) r)).add_right 1
  have hdiv : A.primeSlopes i ∣ m - 1 :=
    Nat.modEq_zero_iff_dvd.mp ((hmod.trans hform).sub_right hm le_rfl)
  have heq : A.primeForm i (primeClassParameter A i m) = m := by
    change A.primeSlopes i * ((m - 1) / A.primeSlopes i) + 1 = m
    rw [Nat.mul_div_cancel' hdiv, Nat.sub_add_cancel hm]
  refine ⟨heq, ?_⟩
  rw [← heq] at hclass
  exact (affine_modEq_iff _ Q _ r (A.primeSlopes_pos i)).mp hclass

theorem canonicalPrimeResidue_prime_parameter {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux main a m : ℕ) [NeZero main] (hm : 1 ≤ m)
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : main.Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime main) :
    m ≡ canonicalPrimeResidue A U e aux main a haux hmain
      [MOD A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * main)] ↔
      A.primeForm (e (.inl 0)) (primeClassParameter A (e (.inl 0)) m) = m ∧
        primeClassParameter A (e (.inl 0)) m ≡ 0 [MOD preSieveModulus U A.modulus] ∧
        primeClassParameter A (e (.inl 0)) m ≡ a [MOD aux] ∧
        main ∣ A.primeForm (e (.inl 1)) (primeClassParameter A (e (.inl 0)) m) := by
  constructor
  · intro hc
    have hrec := primeClassParameter_reconstruction_at_modulus A (e (.inl 0)) _ _ m hm hc
    have hroot := (canonicalParameterRoot_class (preSieveModulus U A.modulus) aux main a
      (A.primeSlopes (e (.inl 1))) _ haux hmain hslope).mpr hrec.2
    exact ⟨hrec.1, hroot.1, hroot.2.1, hroot.2.2⟩
  · rintro ⟨hform, hW, ha, hdiv⟩
    have hc := (canonicalPrimeResidue_at_form A U e aux main a _ haux hmain hslope).mp ⟨hW, ha, hdiv⟩
    rwa [hform] at hc

end

end Erdos287.PairPrimeMoment
