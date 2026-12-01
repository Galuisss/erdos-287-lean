import Erdos287.ClassicalDI.TypeI.Gram.WeightedSource
import Erdos287.ClassicalDI.TypeI.Gram.WeightedMellin
import Erdos287.ClassicalDI.TypeI.Gram.Supports

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open Finset Set MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def actualGramFrequency {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (ε : ℤ) : ℤ :=
  ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0)))

def actualGramUnit {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (aux : ℕ)
    [NeZero (firstFixedModulus A e aux)] : ℕ+ :=
  ⟨A.primeSlopes (e (.inl 1)) * firstFixedModulus A e aux,
    Nat.mul_pos (A.primeSlopes_pos _) (NeZero.pos _)⟩

theorem actualSignedBlockNorm_native_sq_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x θ ξ ρ m : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (h : Payment.TypeIRegion θ ξ ρ m) (hm : m ≤ θ + ξ + 1 / 100)
    (g : FixedScales x θ ξ ρ m) (hD : 1 ≤ g.D) (hC : 1 ≤ g.C) (hW : 1 ≤ g.Wcap)
    (aux : ℕ) (hsf : Squarefree aux) (haux : aux.Coprime (modulus A))
    (hauxN : (aux : ℝ) ≤ N ^ (2 * δ)) [NeZero (firstFixedModulus A e aux)]
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (d R₀ H₀ : ℕ) (hd : 0 < d) (hH₀ : 0 < H₀)
    (hFR : firstFixedModulus A e aux ≤ R₀) (hFH : firstFixedModulus A e aux * H₀ ≤ R₀)
    (ε : ℤ) (hε : actualGramFrequency A e ε ≠ 0) (M twist : ℝ) (hM : 0 ≤ M)
    (R H Cb Ns : Finset ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hCb : ∀ c ∈ Cb, g.C ≤ c ∧ (c : ℝ) ≤ 2 * g.C)
    (hNs : ∀ v ∈ Ns, g.D ≤ v ∧ (v : ℝ) ≤ 2 * g.D)
    (hRphys : g.R = (d : ℝ) * R₀)
    (hWphys : g.Wcap = 4 * ((actualGramFrequency A e ε).natAbs : ℝ) * R₀ * H₀)
    (hu : actualGramUnit A e aux ∈ typeISecondWindowPNats g.U)
    (hscale : ((d ^ 2 * (2 * R₀) * (2 * R₀) : ℕ) : ℝ) ≤ x ^ (3 : ℕ))
    (hrow : ∀ r ∈ R, 0 < r ∧ ((d * r : ℕ) : ℝ) ≤ x ^ (3 : ℕ))
    (hHpos : ∀ h ∈ H, 0 < h) (hprod : ∀ r ∈ R, ∀ h ∈ H, ((r * h : ℕ) : ℝ) ≤ x ^ (3 : ℕ)) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    let F := firstFixedModulus A e aux
    let a := (ε : ℝ) * M * H₀ / ((F : ℝ) * d ^ 2 * R₀ * g.C)
    actualSignedBlockNorm A e N hN1 f d aux ε M twist R H Cb Ns ^ 2 ≤
      (M / ((d : ℝ) ^ 2 * R₀ * g.C)) ^ 2 * N ^ DITail.omega *
        actualFirstRootMass A e N hN1 aux haux *
        (∫ ζ : ℝ, ‖typeIFirstMellinDensity DICutoff.order twist a ζ‖) ^ 2 *
        nativeGramCost g R₀ H₀ (nativeModulusIndex d R₀)
          (nativeDeterminantIndex (actualGramFrequency A e ε) R₀ H₀) := by
  classical
  intro hN1 F a
  let u := actualGramUnit A e aux
  let A₀ := actualGramFrequency A e ε
  let Jv := nativeModulusIndex d R₀
  let Jw := nativeDeterminantIndex A₀ R₀ H₀
  let B := nativeGramCost g R₀ H₀ Jv Jw
  let w : ℝ := ((min F H.card : ℕ) : ℝ) / F
  have hw : 0 ≤ w := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hF0 : (0 : ℝ) < F := by exact_mod_cast NeZero.pos F
  have hR₀ : 0 < R₀ := (NeZero.pos F).trans_le hFR
  have hR0 : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have hH0 : (0 : ℝ) < H₀ := by exact_mod_cast hH₀
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hCb0 := zero_lt_one.trans_le hC
  have hD0 := zero_lt_one.trans_le hD
  have hRrat (r : ℕ) (hr : r ∈ R) : (r : ℝ) / R₀ ∈ Icc (1 : ℝ) 2 := by
    have hh := mem_Ico.mp (hR hr)
    constructor
    · exact (le_div_iff₀ hR0).mpr (by simpa only [one_mul] using (show (R₀ : ℝ) ≤ r by exact_mod_cast hh.1))
    · exact (div_le_iff₀ hR0).mpr (by exact_mod_cast hh.2.le)
  have hHrat (t : ℕ) (ht : t ∈ H) : (t : ℝ) / H₀ ∈ Icc (1 : ℝ) 2 := by
    have hh := mem_Ico.mp (hH ht)
    constructor
    · exact (le_div_iff₀ hH0).mpr (by simpa only [one_mul] using (show (H₀ : ℝ) ≤ t by exact_mod_cast hh.1))
    · exact (div_le_iff₀ hH0).mpr (by exact_mod_cast hh.2.le)
  have hcap : 1 ≤ 4 * (A₀.natAbs : ℝ) * R₀ * H₀ := by simpa only [A₀, ← hWphys] using hW
  have hJw : secondHWindowScale Jw ≤ 2 * g.Wcap := by
    simpa only [Jw, A₀, ← hWphys] using nativeDeterminantScale_upper A₀ R₀ H₀ hcap
  have hsupp (α β : ZMod F) := native_computed_supports d R₀ H₀ hd hR₀ hH₀ R H hR hH F α β A₀ hε
  have hpoint (ζ : ℝ) : w * cutoffClassSource f d R₀ H₀ ζ R H F A₀ g.D g.C u ≤ B :=
    weighted_cutoffClassSource_bound_M0 hx h hm g hD hC hW u hu f hf d hd R H F R₀ H₀ hR hH
      hFR hH₀ hFH hRphys hscale hrow hHpos hprod A₀ hε ζ Jv Jw hJw
      (fun α β => (hsupp α β).1) (fun α β => (hsupp α β).2)
  have hB : 0 ≤ B := by
    dsimp only [B, nativeGramCost]
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (Threshold.pos_of_quarter_le hx).le _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  have hdensity := sourceDensityNorm_weighted_sq f d R₀ H₀ twist a R H F A₀ g.D g.C u hw hB hpoint
  let S := sourceDensityNorm f d R₀ H₀ twist a R H F A₀ g.D g.C u
  let I := ∫ ζ : ℝ, ‖typeIFirstMellinDensity DICutoff.order twist a ζ‖
  let W := N ^ DITail.omega * actualFirstRootMass A e N hN1 aux haux *
    ((F : ℝ) * (min F H.card : ℕ))
  change w * S ^ 2 ≤ I ^ 2 * B at hdensity
  have hactual := actualSignedBlockNorm_le_sourceDensity A e hN aux hsf haux hauxN f d hd ε M twist
    R₀ H₀ g.C g.D hM hR0 hH0 hCb0 hD0 R H Cb Ns hRrat hHrat hCb hNs
  change actualSignedBlockNorm A e N hN1 f d aux ε M twist R H Cb Ns ≤
    M / ((F : ℝ) * d ^ 2 * R₀ * g.C) * Real.sqrt W * S at hactual
  have hsquare := pow_le_pow_left₀ (Real.sqrt_nonneg _) hactual 2
  have hmass : 0 ≤ W :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Threshold.pos_of_quarter_le hN).le _)
      (sum_nonneg fun _ _ => abs_nonneg _)) (by positivity)
  simp only [mul_pow, Real.sq_sqrt hmass] at hsquare
  apply hsquare.trans
  have hscalar : 0 ≤ (M / ((d : ℝ) ^ 2 * R₀ * g.C)) ^ 2 * N ^ DITail.omega *
      actualFirstRootMass A e N hN1 aux haux :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Threshold.pos_of_quarter_le hN).le _))
      (sum_nonneg fun _ _ => abs_nonneg _)
  have hh := mul_le_mul_of_nonneg_left hdensity hscalar
  have heq : (M / ((F : ℝ) * d ^ 2 * R₀ * g.C)) ^ 2 * W * S ^ 2 =
      ((M / ((d : ℝ) ^ 2 * R₀ * g.C)) ^ 2 * N ^ DITail.omega *
        actualFirstRootMass A e N hN1 aux haux) * (w * S ^ 2) := by
    dsimp only [W, w]
    field_simp [hF0.ne'] <;> ring
  change _ ≤ (M / ((d : ℝ) ^ 2 * R₀ * g.C)) ^ 2 * N ^ DITail.omega *
    actualFirstRootMass A e N hN1 aux haux * I ^ 2 * B
  rw [heq]
  convert hh using 1 <;> ring

end

end Erdos287.ClassicalDI.TypeI.Gram
