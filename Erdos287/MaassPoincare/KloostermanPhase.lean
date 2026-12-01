module

public import Erdos287.MaassPoincare.GeometricFactorization
public import Mathlib.Data.ZMod.Units
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

namespace Erdos287.MaassPoincare

open CuspMultiplicity
open scoped MatrixGroups

noncomputable section

/-- The complete actual finite-ring Kloosterman sum in the Fourier expansion. -/
def kloostermanSum (q : ℕ) [NeZero q] (m n : ℤ) : ℂ :=
  ∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q) +
    (n : ZMod q) * (↑u⁻¹ : ZMod q))

/-- The exact geometric phase equals the standard finite-ring additive character. -/
lemma phase_fraction_mul_eq_stdAddChar (q : ℕ) [NeZero q] (n m a d : ℤ) :
    phase n ((a : ℝ) / q) * phase m ((d : ℝ) / q) =
      ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q) + (m : ZMod q) * (d : ZMod q)) := by
  have he : (n : ZMod q) * (a : ZMod q) + (m : ZMod q) * (d : ZMod q) = ((n * a + m * d : ℤ) : ZMod q) := by
    push_cast
    rfl
  rw [he, ZMod.stdAddChar_coe]
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The reduced primitive level row associated to an actual unit residue. -/
def rowOfUnit {N : ℕ} (q : ℕ) [NeZero q] (hN : N ∣ q) (u : (ZMod q)ˣ) : PrimitiveRow N :=
  ⟨((q : ℤ), (((u : ZMod q).val : ℕ) : ℤ)), by
    refine ⟨?_, Or.inl (by change 0 < (q : ℤ); exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)), ?_⟩
    · apply (ZMod.coe_int_isUnit_iff_isCoprime _ q).1
      simp
    · change (N : ℤ) ∣ (q : ℤ)
      exact_mod_cast hN⟩

@[simp] lemma rowOfUnit_first {N : ℕ} (q : ℕ) [NeZero q] (hN : N ∣ q) (u : (ZMod q)ˣ) :
    (rowOfUnit q hN u).val.1 = (q : ℤ) := rfl

@[simp] lemma rowOfUnit_second {N : ℕ} (q : ℕ) [NeZero q] (hN : N ∣ q) (u : (ZMod q)ˣ) :
    (rowOfUnit q hN u).val.2 = (((u : ZMod q).val : ℕ) : ℤ) := rfl

lemma rowOfUnit_topLeft_inv {N : ℕ} (q : ℕ) [NeZero q] (hN : N ∣ q) (u : (ZMod q)ˣ) :
    ((matrixOfRow (rowOfUnit q hN u)).val 0 0 : ZMod q) = (↑u⁻¹ : ZMod q) := by
  let g := (matrixOfRow (rowOfUnit q hN u)).val
  have hrow := matrixOfRow_bottomRow (rowOfUnit q hN u)
  have hc : g 1 0 = (q : ℤ) := congrArg Prod.fst hrow
  have hd : g 1 1 = (((u : ZMod q).val : ℕ) : ℤ) := congrArg Prod.snd hrow
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  have hdetmod := congrArg (fun z : ℤ => (z : ZMod q)) hdet
  push_cast at hdetmod
  rw [hc, hd] at hdetmod
  simp only [Int.cast_natCast, ZMod.natCast_self, mul_zero, sub_zero, ZMod.natCast_zmod_val] at hdetmod
  have hu : (u : ZMod q) * (↑u⁻¹ : ZMod q) = 1 := by exact_mod_cast u.val_inv
  change (g 0 0 : ZMod q) = _
  calc
    (g 0 0 : ZMod q) = (g 0 0 : ZMod q) * ((u : ZMod q) * (↑u⁻¹ : ZMod q)) := by rw [hu, mul_one]
    _ = ((g 0 0 : ZMod q) * (u : ZMod q)) * (↑u⁻¹ : ZMod q) := by ring
    _ = (↑u⁻¹ : ZMod q) := by rw [hdetmod, one_mul]

/-- Each reduced-row arithmetic phase is exactly one actual Kloosterman summand. -/
lemma rowOfUnit_phase {N : ℕ} (q : ℕ) [NeZero q] (hN : N ∣ q) (n m : ℤ) (u : (ZMod q)ˣ) :
    phase n (((matrixOfRow (rowOfUnit q hN u)).val 0 0 : ℝ) / q) *
      phase m (((u : ZMod q).val : ℝ) / q) =
      ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q) +
        (n : ZMod q) * (↑u⁻¹ : ZMod q)) := by
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, rowOfUnit_topLeft_inv, add_comm] using
    phase_fraction_mul_eq_stdAddChar q n m
      ((matrixOfRow (rowOfUnit q hN u)).val 0 0) (((u : ZMod q).val : ℕ) : ℤ)

/-- The complete finite phase collection is the actual all-modulus Kloosterman sum. -/
lemma sum_rowOfUnit_phase {N : ℕ} (q : ℕ) [NeZero q] (hN : N ∣ q) (n m : ℤ) :
    (∑ u : (ZMod q)ˣ,
      phase n (((matrixOfRow (rowOfUnit q hN u)).val 0 0 : ℝ) / q) *
        phase m (((u : ZMod q).val : ℝ) / q)) =
      kloostermanSum q m n := by
  unfold kloostermanSum
  apply Finset.sum_congr rfl
  intro u hu
  exact rowOfUnit_phase q hN n m u

/-- A whole reduced-row modulus block unfolds to the actual Kloosterman sum times the universal
geometric Fourier integral. -/
lemma sum_rowOfUnit_integral {N : ℕ} (q : ℕ) [NeZero q] (hN : N ∣ q) (n m : ℤ)
    (φ : ℝ → ℂ) {y : ℝ} (hy : 0 < y) :
    (∑ u : (ZMod q)ˣ, ∫ x : ℝ, rowFourierKernel n m φ (rowOfUnit q hN u) hy x) =
      kloostermanSum q m n * ∫ t : ℝ, geometricFourierKernel n m φ (q : ℝ)
        (by exact_mod_cast NeZero.ne q) hy t := by
  calc
    (∑ u : (ZMod q)ˣ, ∫ x : ℝ, rowFourierKernel n m φ (rowOfUnit q hN u) hy x) =
        ∑ u : (ZMod q)ˣ,
          (phase n (((matrixOfRow (rowOfUnit q hN u)).val 0 0 : ℝ) / q) *
            phase m (((u : ZMod q).val : ℝ) / q)) *
          ∫ t : ℝ, geometricFourierKernel n m φ (q : ℝ)
            (by exact_mod_cast NeZero.ne q) hy t := by
      apply Finset.sum_congr rfl
      intro u hu
      have hc : 0 < (rowOfUnit q hN u).val.1 := by
        rw [rowOfUnit_first]
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      simpa only [rowOfUnit_first, rowOfUnit_second, Int.cast_natCast] using
        integral_rowFourierKernel_eq_geometric n m φ (rowOfUnit q hN u) hc hy
    _ = kloostermanSum q m n * ∫ t : ℝ, geometricFourierKernel n m φ (q : ℝ)
        (by exact_mod_cast NeZero.ne q) hy t := by
      rw [← Finset.sum_mul, sum_rowOfUnit_phase]

/-- Exact fixed-modulus geometric Fourier block, including all integer bottom-row translates and
all invertible residue classes. Continuity and positive height support close every convergence input. -/
lemma hasSum_modulus_fourierBlock {N : ℕ} (q : ℕ) [NeZero q] (hN : N ∣ q) (n m : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {y : ℝ} (hy : 0 < y) :
    HasSum
      (fun k : ℤ => ∑ u : (ZMod q)ˣ,
        fourierCoefficient
          (fun z => seed n φ ((matrixOfRow (shiftRow (rowOfUnit q hN u) k)).val • z)) m hy)
      (kloostermanSum q m n * ∫ t : ℝ, geometricFourierKernel n m φ (q : ℝ)
        (by exact_mod_cast NeZero.ne q) hy t) := by
  have hh : HasSum
      (fun k : ℤ => ∑ u : (ZMod q)ˣ,
        fourierCoefficient
          (fun z => seed n φ ((matrixOfRow (shiftRow (rowOfUnit q hN u) k)).val • z)) m hy)
      (∑ u : (ZMod q)ˣ, ∫ x : ℝ, rowFourierKernel n m φ (rowOfUnit q hN u) hy x) := by
    apply hasSum_sum
    intro u hu
    apply hasSum_shifted_fourierCoefficient n m hφ hb hcut _ _ hy
    rw [rowOfUnit_first]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rwa [sum_rowOfUnit_integral] at hh

end

end Erdos287.MaassPoincare
