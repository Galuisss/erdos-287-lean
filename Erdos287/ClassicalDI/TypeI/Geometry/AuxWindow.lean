import Erdos287.ClassicalDI.TypeI.Geometry.UnitWindow

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

def firstUnitBase {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) : ℕ :=
  A.primeSlopes (e (.inl 1)) * (A.primeSlopes (e (.inl 0)) * modulus A)

def firstAuxUnitScale {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (auxBlock : ℕ) : ℝ :=
  (firstUnitBase A e : ℝ) * (2 : ℝ) ^ auxBlock

theorem firstUnitBase_gt_one {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) : 1 < firstUnitBase A e := by
  have hi := A.primeSlopes_pos (e (.inl 0))
  have hj := A.primeSlopes_pos (e (.inl 1))
  have hw := modulus_pos A
  have hn := firstSlope_ne A e
  have hlarge : 2 ≤ A.primeSlopes (e (.inl 1)) ∨ 2 ≤ A.primeSlopes (e (.inl 0)) := by omega
  have hp : 2 ≤ A.primeSlopes (e (.inl 1)) * A.primeSlopes (e (.inl 0)) := by
    rcases hlarge with hh | hh <;> nlinarith
  have hh : A.primeSlopes (e (.inl 1)) * A.primeSlopes (e (.inl 0)) ≤
      A.primeSlopes (e (.inl 1)) * A.primeSlopes (e (.inl 0)) * modulus A :=
    le_mul_of_one_le_right (Nat.zero_le _) hw
  simpa only [firstUnitBase, mul_assoc] using (by omega :
    1 < A.primeSlopes (e (.inl 1)) * A.primeSlopes (e (.inl 0)) * modulus A)

theorem firstAuxUnitScale_gt_one {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (auxBlock : ℕ) :
    1 < firstAuxUnitScale A e auxBlock := by
  have hb : (1 : ℝ) < firstUnitBase A e := by exact_mod_cast firstUnitBase_gt_one A e
  exact hb.trans_le (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

theorem actualGramUnit_cast {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (aux : ℕ) [NeZero (firstFixedModulus A e aux)] :
    ((Gram.actualGramUnit A e aux : ℕ) : ℝ) = (firstUnitBase A e : ℝ) * aux := by
  change ((A.primeSlopes (e (.inl 1)) *
    (A.primeSlopes (e (.inl 0)) * modulus A * aux) : ℕ) : ℝ) = _
  simp only [firstUnitBase, Nat.cast_mul]
  ring

theorem actualGramUnit_in_auxWindow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (auxBlock : ℕ)
    (a : ActualAux A e N hN auxBlock) :
    Gram.actualGramUnit A e a.val ∈ typeISecondWindowPNats (firstAuxUnitScale A e auxBlock) := by
  have hb : 0 ≤ (firstUnitBase A e : ℝ) := Nat.cast_nonneg _
  have hlo : (2 : ℝ) ^ auxBlock ≤ a.val := by exact_mod_cast a.dyadic_bounds.1
  have hhi : (a.val : ℝ) ≤ 2 * (2 : ℝ) ^ auxBlock := by
    exact_mod_cast (by simpa only [pow_succ, mul_comm] using a.dyadic_bounds.2.le : a.val ≤ 2 * 2 ^ auxBlock)
  have hlow : firstAuxUnitScale A e auxBlock ≤ ((Gram.actualGramUnit A e a.val : ℕ) : ℝ) := by
    rw [actualGramUnit_cast]
    exact mul_le_mul_of_nonneg_left hlo hb
  have hupp : ((Gram.actualGramUnit A e a.val : ℕ) : ℝ) ≤ 2 * firstAuxUnitScale A e auxBlock := by
    rw [actualGramUnit_cast]
    convert mul_le_mul_of_nonneg_left hhi hb using 1 <;> unfold firstAuxUnitScale <;> ring
  apply mem_subtype.mpr
  have hU0 : 0 ≤ firstAuxUnitScale A e auxBlock := (zero_lt_one.trans (firstAuxUnitScale_gt_one A e auxBlock)).le
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(Gram.actualGramUnit A e a.val).property,
    (Nat.le_floor_iff (by positivity : 0 ≤ 2 * firstAuxUnitScale A e auxBlock)).mpr hupp⟩, hlow⟩

theorem firstUnitBase_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) :
    (firstUnitBase A e : ℝ) ≤ x ^ (2 * DITail.omega) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hw : (1 : ℝ) ≤ modulus A := by exact_mod_cast modulus_pos A
  have hAi := Dispersion.fixed_modulus_le_omega A hD hN (e (.inl 0))
  have hAj : (A.primeSlopes (e (.inl 1)) : ℝ) ≤ N ^ DITail.omega :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hw).trans
      (Dispersion.fixed_modulus_le_omega A hD hN (e (.inl 1)))
  calc
    _ = (A.primeSlopes (e (.inl 1)) : ℝ) *
        ((A.primeSlopes (e (.inl 0)) : ℝ) * modulus A) := by simp only [firstUnitBase, Nat.cast_mul]
    _ ≤ N ^ DITail.omega * N ^ DITail.omega := mul_le_mul hAj hAi (by positivity) (by positivity)
    _ = N ^ (2 * DITail.omega) := by rw [← Real.rpow_add hN0]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow hN0.le hNx (by norm_num [DITail.omega])

theorem firstAuxUnitScale_bounds_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) (auxBlock : ℕ) :
    let θ := dyadicLabelExponent x auxBlock
    x ^ (θ - scaleSlack) ≤ firstAuxUnitScale A e auxBlock ∧
      firstAuxUnitScale A e auxBlock ≤ x ^ (θ + scaleSlack) := by
  intro θ
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).trans_le hNx
  have hx0 := zero_lt_one.trans hx1
  have hpow : x ^ θ = (2 : ℝ) ^ auxBlock := rpow_dyadicLabelExponent hx1 _
  have hb : (1 : ℝ) ≤ firstUnitBase A e := by exact_mod_cast (firstUnitBase_gt_one A e).le
  constructor
  · have he : θ - scaleSlack ≤ θ := by norm_num [scaleSlack, Payment.dyadicSlack]
    apply (Real.rpow_le_rpow_of_exponent_le hx1.le he).trans
    rw [hpow]
    exact le_mul_of_one_le_left (by positivity) hb
  · unfold firstAuxUnitScale
    calc
      _ ≤ x ^ (2 * DITail.omega) * x ^ θ := by
        rw [hpow]
        exact mul_le_mul_of_nonneg_right (firstUnitBase_bound_M0 A e hD hN hNx) (by positivity)
      _ = x ^ (θ + 2 * DITail.omega) := by rw [← Real.rpow_add hx0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1.le
        (by norm_num [scaleSlack, Payment.dyadicSlack, DITail.omega])

end
end Erdos287.ClassicalDI.TypeI
