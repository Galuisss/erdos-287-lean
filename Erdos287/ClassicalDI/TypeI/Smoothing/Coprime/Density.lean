import Erdos287.ClassicalDI.TypeI.Smoothing.Point
import Erdos287.ClassicalDI.Dispersion.GammaFactored.Core
import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.ReciprocalTail
import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.DensityMass

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def actualSplitRootDensityMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (short aux r : ℕ) : ℝ := by
  classical
  exact if h : Dispersion.poissonLabelGood A e N short aux r then
    (∑ a ∈ retainedAuxiliaryRoots A e aux,
      ‖retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux r h.2.1 a‖) /
      (firstLabelModulus A e short aux r).totient
  else 0

theorem actualSplitRootDensityMass_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (short aux r : ℕ) :
    0 ≤ actualSplitRootDensityMass A e N hN f short aux r := by
  unfold actualSplitRootDensityMass
  split_ifs <;> positivity

theorem actualSplitRootDensityMass_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (short aux r : ℕ) (hs : 0 < short) (haux : 0 < aux) (hr : 0 < r)
    (hrN : (r : ℝ) ≤ N ^ (3 : ℕ)) (hrsN : ((r * short : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) :
    actualSplitRootDensityMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f short aux r ≤
      N ^ (3 / (10 : ℝ) ^ 18) * (r : ℝ)⁻¹ * (short : ℝ)⁻¹ * (aux.totient : ℝ)⁻¹ := by
  classical
  have hN0 := Threshold.pos_of_quarter_le hN
  have hφq : (0 : ℝ) < (r * short).totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hr hs)
  have hφa : (0 : ℝ) < aux.totient := by exact_mod_cast Nat.totient_pos.mpr haux
  have hqinv := inv_totient_le_tiny_rpow_div_M26 (Threshold.legacy_quarter_le hN)
    (r * short) (Nat.mul_pos hr hs) hrsN
  by_cases h : Dispersion.poissonLabelGood A e N short aux r
  · rw [actualSplitRootDensityMass, dite_eq_left h]
    have hmass := Dispersion.retainedRootWFWeight_l1_bound A preCutoff e hN f hf aux r
      h.1 h.2.1 h.2.2.1 hr hrN
    have hqc : (r * short).Coprime aux := h.2.2.2.2.1.of_dvd_right (dvd_mul_left _ _)
    have hφ := canonicalPrimeModulus_totient_lower A preCutoff e (r * short) aux (Nat.mul_pos hr hs) haux hqc
    have hden : (0 : ℝ) < (firstLabelModulus A e short aux r).totient := by
      simpa only [firstLabelModulus, SieveModel.modulus] using
        (show (0 : ℝ) < (A.primeSlopes (e (.inl 0)) *
          (preSieveModulus preCutoff A.modulus * aux * (r * short))).totient by
          exact_mod_cast Nat.totient_pos.mpr (canonical_prime_modulus_pos A preCutoff e haux (Nat.mul_pos hr hs)))
    have hφR : ((r * short).totient : ℝ) * aux.totient ≤ (firstLabelModulus A e short aux r).totient := by
      simpa only [firstLabelModulus, SieveModel.modulus, Nat.cast_mul] using
        (show (((r * short).totient * aux.totient : ℕ) : ℝ) ≤
          (A.primeSlopes (e (.inl 0)) *
            (preSieveModulus preCutoff A.modulus * aux * (r * short))).totient by exact_mod_cast hφ)
    calc
      _ ≤ N ^ (2 / (10 : ℝ) ^ 18) / (firstLabelModulus A e short aux r).totient :=
        div_le_div_of_nonneg_right hmass hden.le
      _ ≤ N ^ (2 / (10 : ℝ) ^ 18) / (((r * short).totient : ℝ) * aux.totient) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hφq hφa) hφR
      _ = N ^ (2 / (10 : ℝ) ^ 18) * ((r * short).totient : ℝ)⁻¹ * (aux.totient : ℝ)⁻¹ := by
        rw [div_eq_mul_inv, mul_inv_rev]; ring
      _ ≤ N ^ (2 / (10 : ℝ) ^ 18) *
          (N ^ (1 / (10 : ℝ) ^ 18) * ((r * short : ℕ) : ℝ)⁻¹) * (aux.totient : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqinv (by positivity)) (by positivity)
      _ = _ := by
        rw [Nat.cast_mul, mul_inv_rev]
        rw [show N ^ (3 / (10 : ℝ) ^ 18) = N ^ (2 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) by
          rw [← Real.rpow_add hN0]; congr 1; ring]
        ring
  · rw [actualSplitRootDensityMass, dite_eq_right h]
    positivity

theorem unitLabelPoint_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (short aux r m : ℕ) (hm : 1 ≤ m) :
    ‖Dispersion.GammaFactored.unitLabelPoint A e N hN f short aux r m‖ ≤
      ‖rootColumnCoefficient A preCutoff e (SieveModel.markedCoefficients e N hN) f short m 1 aux r‖ +
        actualSplitRootDensityMass A e N hN f short aux r := by
  classical
  by_cases h : Dispersion.poissonLabelGood A e N short aux r
  · unfold Dispersion.GammaFactored.unitLabelPoint actualSplitRootDensityMass
    rw [dite_eq_left h, dite_eq_left h]
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) * (modulus A * aux * (r * short))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A preCutoff e
      (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    have hb := unitRootShortRow_singleton_bound (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux r h.2.1)
      Q (fun a => canonicalPrimeResidue A preCutoff e aux (r * short) a h.2.1 h.2.2.2.2.1) m
    have hc := rootColumnCoefficient_canonical A preCutoff e (SieveModel.markedCoefficients e N hN)
      f short m 1 aux r (by simpa only [mul_one] using hm) h.2.1
      (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.2.1 h.2.2.2.2.2
    have he : (∑ a ∈ retainedAuxiliaryRoots A e aux,
        retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux r h.2.1 a *
          (if (m : ZMod Q) =
            (canonicalPrimeResidue A preCutoff e aux (r * short) a h.2.1 h.2.2.2.2.1 : ZMod Q)
            then (1 : ℂ) else 0)) =
        rootColumnCoefficient A preCutoff e (SieveModel.markedCoefficients e N hN) f short m 1 aux r := by
      rw [hc]
      apply sum_congr rfl
      intro a ha
      simp only [retainedRootWFWeight, ZMod.natCast_eq_natCast_iff, Nat.mul_one m]
      rfl
    rw [he] at hb
    exact hb
  · rw [Dispersion.GammaFactored.unitLabelPoint, dite_eq_right h, norm_zero]
    exact add_nonneg (norm_nonneg _) (actualSplitRootDensityMass_nonneg A e N hN f short aux r)

def wfCommonDivisorDensityMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (T S K D : ℕ) : ℝ :=
  ∑ d ∈ Ioc K D, ∑ r ∈ Icc 1 T, ∑ s ∈ Icc 1 S,
    if d ∣ r ∧ d ∣ s then ‖squarefreeArithmeticFactor g s‖ *
      ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
        actualSplitRootDensityMass A e N hN f s aux r else 0

theorem wfCommonDivisorDensityMass_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (T S K D : ℕ) :
    0 ≤ wfCommonDivisorDensityMass A e N hN f g T S K D := by
  apply sum_nonneg
  intro d hd
  apply sum_nonneg
  intro r hr
  apply sum_nonneg
  intro s hs
  split_ifs
  · exact mul_nonneg (norm_nonneg _) (sum_nonneg fun aux ha => actualSplitRootDensityMass_nonneg A e N hN f s aux r)
  · exact le_rfl

end
end Erdos287.ClassicalDI.TypeI
