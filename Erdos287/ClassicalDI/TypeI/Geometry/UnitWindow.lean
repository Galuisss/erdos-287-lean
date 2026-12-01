import Erdos287.ClassicalDI.TypeI.Gram.NativeActual
import Erdos287.ClassicalDI.TypeI.Auxiliary
import Erdos287.ClassicalDI.Dispersion.GammaGeometry
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MainCoefficient

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

theorem firstSlope_ne {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) :
    A.primeSlopes (e (.inl 1)) ≠ A.primeSlopes (e (.inl 0)) := by
  intro hs
  have he := e.injective (sharedWF_primeSlopes_injective A hs)
  have h10 : (1 : Fin 2) = 0 := Sum.inl.inj he
  have hn := congrArg Fin.val h10
  omega

theorem actualGramFrequency_nonzero {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {ε : ℤ} (hε : ε ≠ 0) :
    Gram.actualGramFrequency A e ε ≠ 0 := by
  apply mul_ne_zero hε
  intro hs
  exact firstSlope_ne A e (Int.ofNat.inj (sub_eq_zero.mp hs))

theorem actualGramFrequency_natAbs_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {ε : ℤ} (hε : ε.natAbs = 1) :
    (Gram.actualGramFrequency A e ε).natAbs ≤ A.modulus := by
  have hi : A.primeSlopes (e (.inl 0)) ≤ A.modulus :=
    Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus _)
  have hj : A.primeSlopes (e (.inl 1)) ≤ A.modulus :=
    Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus _)
  rw [Gram.actualGramFrequency, Int.natAbs_mul, hε, one_mul]
  omega

theorem templateModulus_le_omega (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (A.modulus : ℝ) ≤ N ^ DITail.omega := by
  have hw : (1 : ℝ) ≤ modulus A := by exact_mod_cast modulus_pos A
  have hk : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  apply le_trans _ (Dispersion.fixedTemplateBase_le_omega A hD hN)
  calc
    (A.modulus : ℝ) = 1 * A.modulus * 1 * 1 := by ring
    _ ≤ (10 : ℝ) ^ (100 : ℕ) * A.modulus * modulus A * sieveDimension := by gcongr; norm_num

theorem actualGramFrequency_le_omega {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    {ε : ℤ} (hε : ε.natAbs = 1) :
    ((Gram.actualGramFrequency A e ε).natAbs : ℝ) ≤ x ^ DITail.omega := by
  have hn : ((Gram.actualGramFrequency A e ε).natAbs : ℝ) ≤ A.modulus :=
    by exact_mod_cast actualGramFrequency_natAbs_bound A e hε
  exact (hn.trans (templateModulus_le_omega A hD hN)).trans
    (Real.rpow_le_rpow (Threshold.pos_of_quarter_le hN).le hNx (by norm_num [DITail.omega]))

theorem firstNaturalUnit_in_window {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (aux : ℕ)
    [NeZero (firstFixedModulus A e aux)] :
    Gram.actualGramUnit A e aux ∈ typeISecondWindowPNats ((Gram.actualGramUnit A e aux : ℕ) : ℝ) := by
  apply mem_subtype.mpr
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨(Gram.actualGramUnit A e aux).property, ?_⟩, le_rfl⟩
  change (Gram.actualGramUnit A e aux : ℕ) ≤
    ⌊(2 : ℝ) * ((Gram.actualGramUnit A e aux : ℕ) : ℝ)⌋₊
  rw [show (2 : ℝ) * ((Gram.actualGramUnit A e aux : ℕ) : ℝ) =
    ((2 * (Gram.actualGramUnit A e aux : ℕ) : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
  omega

theorem firstNaturalUnit_gt_one {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {aux : ℕ} (ha : 0 < aux)
    [NeZero (firstFixedModulus A e aux)] :
    1 < (Gram.actualGramUnit A e aux : ℝ) := by
  have hi := A.primeSlopes_pos (e (.inl 0))
  have hj := A.primeSlopes_pos (e (.inl 1))
  have hw := modulus_pos A
  have hn := firstSlope_ne A e
  have hp : 1 < A.primeSlopes (e (.inl 1)) * A.primeSlopes (e (.inl 0)) := by
    have hlarge : 2 ≤ A.primeSlopes (e (.inl 1)) ∨ 2 ≤ A.primeSlopes (e (.inl 0)) := by omega
    rcases hlarge with hh | hh <;> nlinarith
  have hwa : 1 ≤ modulus A * aux := Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hw ha).ne'
  have hh := Nat.mul_le_mul_left (A.primeSlopes (e (.inl 1)) * A.primeSlopes (e (.inl 0))) hwa
  change 1 < ((A.primeSlopes (e (.inl 1)) *
    (A.primeSlopes (e (.inl 0)) * modulus A * aux) : ℕ) : ℝ)
  exact_mod_cast hp.trans_le (by simpa only [mul_one, mul_assoc] using hh)

theorem firstNaturalUnit_bounds_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) (auxBlock : ℕ)
    (a : ActualAux A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock) :
    let θ := dyadicLabelExponent x auxBlock
    x ^ (θ - scaleSlack) ≤ (Gram.actualGramUnit A e a.val : ℝ) ∧
      (Gram.actualGramUnit A e a.val : ℝ) ≤ x ^ (θ + scaleSlack) := by
  intro θ
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx0 := hN0.trans_le hNx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).trans_le hNx
  have hw : (1 : ℝ) ≤ modulus A := by exact_mod_cast modulus_pos A
  have hi : (1 : ℝ) ≤ A.primeSlopes (e (.inl 0)) := by exact_mod_cast A.primeSlopes_pos _
  have hj : (1 : ℝ) ≤ A.primeSlopes (e (.inl 1)) := by exact_mod_cast A.primeSlopes_pos _
  have hbase : 1 ≤ (A.primeSlopes (e (.inl 1)) : ℝ) *
      ((A.primeSlopes (e (.inl 0)) : ℝ) * modulus A) :=
    one_le_mul_of_one_le_of_one_le hj (one_le_mul_of_one_le_of_one_le hi hw)
  have hAi := Dispersion.fixed_modulus_le_omega A hD hN (e (.inl 0))
  have hAj : (A.primeSlopes (e (.inl 1)) : ℝ) ≤ N ^ DITail.omega :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hw).trans
      (Dispersion.fixed_modulus_le_omega A hD hN (e (.inl 1)))
  have hbasehi : (A.primeSlopes (e (.inl 1)) : ℝ) *
      ((A.primeSlopes (e (.inl 0)) : ℝ) * modulus A) ≤ x ^ (2 * DITail.omega) := by
    calc
      _ ≤ N ^ DITail.omega * N ^ DITail.omega :=
        mul_le_mul hAj hAi (by positivity) (by positivity)
      _ = N ^ (2 * DITail.omega) := by rw [← Real.rpow_add hN0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow hN0.le hNx (by norm_num [DITail.omega])
  have hpow : x ^ θ = (2 : ℝ) ^ auxBlock := rpow_dyadicLabelExponent hx1 _
  have hlo : x ^ θ ≤ (a.val : ℝ) := by rw [hpow]; exact_mod_cast a.dyadic_bounds.1
  have hhi : (a.val : ℝ) ≤ 2 * x ^ θ := by
    rw [hpow]
    exact_mod_cast (by simpa only [pow_succ, mul_comm] using a.dyadic_bounds.2.le : a.val ≤ 2 * 2 ^ auxBlock)
  have h2 : (2 : ℝ) ≤ x ^ DITail.omega :=
    ((by norm_num : (2 : ℝ) ≤ 100).trans (Dispersion.hundred_le_omega_power hN)).trans
      (Real.rpow_le_rpow hN0.le hNx (by norm_num [DITail.omega]))
  have heq : (Gram.actualGramUnit A e a.val : ℝ) =
      (A.primeSlopes (e (.inl 1)) : ℝ) *
        ((A.primeSlopes (e (.inl 0)) : ℝ) * modulus A) * a.val := by
    change ((A.primeSlopes (e (.inl 1)) *
      (A.primeSlopes (e (.inl 0)) * modulus A * a.val) : ℕ) : ℝ) = _
    push_cast
    ring
  constructor
  · rw [heq]
    exact (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num [scaleSlack, Payment.dyadicSlack])).trans
      (hlo.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hbase))
  · rw [heq]
    calc
      _ ≤ x ^ (2 * DITail.omega) * (2 * x ^ θ) :=
        mul_le_mul hbasehi hhi (Nat.cast_nonneg _) (by positivity)
      _ ≤ x ^ (2 * DITail.omega) * (x ^ DITail.omega * x ^ θ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
      _ = x ^ (θ + 3 * DITail.omega) := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1.le
        (by norm_num [DITail.omega, scaleSlack, Payment.dyadicSlack])

end
end Erdos287.ClassicalDI.TypeI
