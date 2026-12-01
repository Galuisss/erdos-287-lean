import Erdos287.RootDistributionReduction.ModerateTypeI.RootPhaseSeparation

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem zmod_bezout_inverse_left (m n : ℕ) (h : m.Coprime n) :
    (m.gcdA n : ZMod n) = (m : ZMod n)⁻¹ := by
  have hu := (ZMod.isUnit_iff_coprime m n).mpr h
  have he : (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n = 1 := by
    have hh := Nat.gcd_eq_gcd_ab m n
    rw [h.gcd_eq_one] at hh
    exact_mod_cast hh.symm
  have hz := congrArg (fun t : ℤ ↦ (t : ZMod n)) he
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, add_zero, Int.cast_one] at hz
  have hi := congrArg (fun t : ZMod n ↦ (m : ZMod n)⁻¹ * t) hz
  simpa only [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul, mul_one] using hi

/-- Exact first-Poisson separation into the affine principal root and the fixed/auxiliary phase. -/
theorem canonicalFirstPoissonPhase_split {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux main a F v : ℕ) [NeZero main] [NeZero F]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : main.Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime main) (hF : main.Coprime F)
    (hv : v.Coprime (main * F)) (h : ℤ) :
    Kloosterman.reciprocalPhase (main * F)
      (h * (canonicalPrimeResidue A U e aux main a haux hmain : ℤ)) (v : ZMod (main * F)) =
      Kloosterman.reciprocalPhase main (h * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
        ((A.primeSlopes (e (.inl 1)) * F * v : ℕ) : ZMod main) *
      ZMod.stdAddChar ((h : ZMod F) * (canonicalPrimeResidue A U e aux main a haux hmain : ZMod F) *
        (main : ZMod F)⁻¹ * (v : ZMod F)⁻¹) := by
  have hvm := hv.of_dvd_right (dvd_mul_right main F)
  have hvF := hv.of_dvd_right (dvd_mul_left F main)
  have hvmU := (ZMod.isUnit_iff_coprime v main).mpr hvm
  have hvFU := (ZMod.isUnit_iff_coprime v F).mpr hvF
  rw [reciprocalPhase_coprime_product main F hF _ v hv]
  have hprimary : Kloosterman.reciprocalPhase main
      ((h * (canonicalPrimeResidue A U e aux main a haux hmain : ℤ)) * main.gcdB F) (v : ZMod main) =
      Kloosterman.reciprocalPhase main (h * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
        ((A.primeSlopes (e (.inl 1)) * F * v : ℕ) : ZMod main) := by
    calc
      _ = ZMod.stdAddChar ((main.gcdB F : ZMod main) * (h : ZMod main) *
          (canonicalPrimeResidue A U e aux main a haux hmain : ZMod main) * (v : ZMod main)⁻¹) := by
        rw [Kloosterman.reciprocalPhase, ite_eq_left hvmU]
        congr 1
        push_cast
        ring
      _ = _ := canonicalPrimaryPoissonPhase A U e aux main a F v haux hmain hslope hF hvm h
  have houter : Kloosterman.reciprocalPhase F
      ((h * (canonicalPrimeResidue A U e aux main a haux hmain : ℤ)) * main.gcdA F) (v : ZMod F) =
      ZMod.stdAddChar ((h : ZMod F) * (canonicalPrimeResidue A U e aux main a haux hmain : ZMod F) *
        (main : ZMod F)⁻¹ * (v : ZMod F)⁻¹) := by
    rw [Kloosterman.reciprocalPhase, ite_eq_left hvFU]
    simp only [Int.cast_mul, Int.cast_natCast, zmod_bezout_inverse_left main F hF]
  rw [hprimary, houter]

/-- Literal finite residue-class regrouping before the first Cauchy inequality. -/
theorem sum_modulus_frequency_classes {K : Type*} [AddCommMonoid K]
    (R : Finset ℕ) (H : Finset ℤ) (q : ℕ) [NeZero q] (F : ℕ → ℤ → K) :
    (∑ r ∈ R, ∑ h ∈ H, F r h) = ∑ u : ZMod q, ∑ v : ZMod q,
      (R.filter (fun r : ℕ ↦ (r : ZMod q) = u)).sum (fun r : ℕ ↦
        (H.filter (fun h : ℤ ↦ (h : ZMod q) = v)).sum (fun h : ℤ ↦ F r h)) := by
  classical
  have hR : ∀ r ∈ R, (r : ZMod q) ∈ (univ : Finset (ZMod q)) := fun r hr ↦ mem_univ _
  have hH : ∀ h ∈ H, (h : ZMod q) ∈ (univ : Finset (ZMod q)) := fun h hh ↦ mem_univ _
  rw [← sum_fiberwise_of_maps_to hR (fun r ↦ ∑ h ∈ H, F r h)]
  apply sum_congr rfl
  intro u hu
  have he (r : ℕ) : (∑ h ∈ H, F r h) =
      ∑ v : ZMod q, (H.filter (fun h : ℤ ↦ (h : ZMod q) = v)).sum (fun h : ℤ ↦ F r h) :=
    (sum_fiberwise_of_maps_to hH (F r)).symm
  simp_rw [he]
  exact sum_comm

end

end Erdos287.PairPrimeMoment
