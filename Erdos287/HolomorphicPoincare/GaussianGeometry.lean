import Erdos287.HolomorphicPoincare.GaussianModuli
import Erdos287.MaassPoincare.ExplicitKernel

/-! Exact Gaussian Bruhat-cell geometry on actual congruence cusp cosets. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare CuspMultiplicity
open scoped MatrixGroups ModularForm

lemma phase_zero (x : ℝ) : phase 0 x = 1 := by simp [phase]

lemma gaussianGeometricKernel_eq_line (n : ℕ) (ε : ℝ) {c y : ℝ} (hc : c ≠ 0)
    (hy : 0 < y) (t : ℝ) :
    geometricKernel 1 n 0 c hc hy t *
      (Real.exp (-ε / (scaledInversion c hc • horocyclePoint t y hy).im) : ℂ) =
        (1 / (c : ℂ) ^ 2) * gaussianLineKernel n c ε y t := by
  rw [geometricKernel_eq_exponential, scaledInversion_horocycle_im]
  simp only [Nat.reduceMul, Int.cast_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  have he : -ε / (y / (c ^ 2 * (t ^ 2 + y ^ 2))) = -(ε * c ^ 2 / y) * (t ^ 2 + y ^ 2) := by
    field_simp
  rw [he]
  unfold gaussianLineKernel holomorphicLineKernel lineParameter
  rw [linePoint_eq_horocycle hy]
  simp only [zpow_neg, zpow_natCast, one_div, mul_assoc, zero_mul, Complex.exp_zero, mul_one]
  rfl

lemma gaussianRowTerm_eq_line {N : ℕ} (n : ℕ) (ε : ℝ) (r : PrimitiveRow N)
    (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    gaussianTerm n ε (mkCoset (matrixOfRow r)) (horocyclePoint x y hy) =
      phase n (((matrixOfRow r).val 0 0 : ℝ) / (r.val.1 : ℝ)) *
        ((1 / (r.val.1 : ℂ) ^ 2) *
          gaussianLineKernel n r.val.1 ε y (x + (r.val.2 : ℝ) / (r.val.1 : ℝ))) := by
  have hhol := rowFourierKernel_eq_geometric 1 n 0 r hc hy x
  simp only [rowFourierKernel, neg_zero, phase_zero, mul_one, Nat.cast_ofNat] at hhol
  have hheight : height (mkCoset (matrixOfRow r)) (horocyclePoint x y hy) =
      (scaledInversion (r.val.1 : ℝ) (by exact_mod_cast hc.ne') •
        horocyclePoint (x + (r.val.2 : ℝ) / (r.val.1 : ℝ)) y hy).im := by
    rw [height_mk, matrixOfRow_im, scaledInversion_horocycle_im]
    unfold imageHeight
    field_simp
  rw [gaussianTerm, term_mk]
  change (seed n ∣[(2 : ℤ)] (matrixOfRow r).val) (horocyclePoint x y hy) *
    (Real.exp (-ε / height (mkCoset (matrixOfRow r)) (horocyclePoint x y hy)) : ℂ) = _
  rw [hhol, hheight, mul_assoc,
    gaussianGeometricKernel_eq_line n ε (by exact_mod_cast hc.ne') hy]
  simp only [Complex.ofReal_intCast]

lemma gaussianRowTerm_shift {N : ℕ} (n : ℕ) (ε : ℝ) (r : PrimitiveRow N)
    (k : ℤ) (z : UpperHalfPlane) :
    gaussianTerm n ε (mkCoset (matrixOfRow (shiftRow r k))) z =
      gaussianTerm n ε (mkCoset (matrixOfRow r)) ((k : ℝ) +ᵥ z) := by
  have hb : modularBottomRow ((matrixOfRow r).val * ModularGroup.T ^ k) = (shiftRow r k).val := by
    rw [modularBottomRow_mul_translation]
    have hh := matrixOfRow_bottomRow r
    have hc := congrArg Prod.fst hh
    have hd := congrArg Prod.snd hh
    change (matrixOfRow r).val 1 0 = r.val.1 at hc
    change (matrixOfRow r).val 1 1 = r.val.2 at hd
    simp only [hc, hd, shiftRow]
  have he : cosetRow (matrixOfRow (shiftRow r k)).val =
      cosetRow ((matrixOfRow r).val * ModularGroup.T ^ k) := by
    simp only [cosetRow, matrixOfRow_bottomRow, hb]
  have hcos : mkCoset (matrixOfRow (shiftRow r k)) =
      rightEquiv (translation N k) (mkCoset (matrixOfRow r)) := Quotient.sound he
  rw [hcos, ← gaussianTerm_slash]
  rw [ModularForm.SL_slash_apply]
  have hden : denom (ModularGroup.T ^ k : SL(2, ℤ)) z = 1 := by
    rw [ModularGroup.denom_apply]
    simp [ModularGroup.coe_T_zpow]
  change gaussianTerm n ε (mkCoset (matrixOfRow r)) (ModularGroup.T ^ k • z) *
    denom (ModularGroup.T ^ k : SL(2, ℤ)) z ^ (-(2 : ℤ)) = _
  rw [hden, one_zpow, mul_one, modular_T_zpow_smul]

lemma rowOfUnit_reciprocalPhase {N : ℕ} (q : ℕ) [NeZero q] (hN : N ∣ q)
    (n : ℕ) (u : (ZMod q)ˣ) :
    phase n (((matrixOfRow (rowOfUnit q hN u)).val 0 0 : ℝ) / q) =
      Kloosterman.reciprocalPhase q n (u : ZMod q) := by
  have hh := rowOfUnit_phase q hN (n : ℤ) 0 u
  simpa only [phase_zero, mul_one, Int.cast_zero, zero_mul, zero_add,
    Kloosterman.reciprocalPhase, u.isUnit, if_pos, ZMod.inv_coe_unit] using hh

lemma gaussian_parameterRow {N : ℕ} (n : ℕ) (ε : ℝ) (q : Modulus N)
    (u : (ZMod q.val)ˣ) (k : ℤ) (z : UpperHalfPlane) :
    gaussianTerm n ε (mkCoset (matrixOfRow (parameterRow ⟨q, u, k⟩))) z =
      (1 / (q.val : ℂ) ^ 2) * Kloosterman.reciprocalPhase q.val n (u : ZMod q.val) *
        gaussianLineKernel n q.val ε z.im ((z.re + k) + ((u : ZMod q.val).val : ℝ) / q.val) := by
  have hc : 0 < (rowOfUnit q.val q.property.2 u).val.1 := by
    rw [rowOfUnit_first]
    exact_mod_cast q.property.1
  have hz : horocyclePoint z.re z.im z.im_pos = z := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> rfl
  change gaussianTerm n ε (mkCoset (matrixOfRow
    (shiftRow (rowOfUnit q.val q.property.2 u) k))) z = _
  rw [gaussianRowTerm_shift, ← hz, ← horocyclePoint_add_int,
    gaussianRowTerm_eq_line n ε _ hc z.im_pos]
  simp only [rowOfUnit_first, rowOfUnit_second, Int.cast_natCast, rowOfUnit_reciprocalPhase,
    horocyclePoint_im, horocyclePoint_re]
  ring

end

end Erdos287.HolomorphicPoincare
