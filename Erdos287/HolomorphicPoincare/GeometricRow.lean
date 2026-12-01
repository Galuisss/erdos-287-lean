module

public import Erdos287.HolomorphicPoincare.ReciprocalPower
public import Erdos287.MaassPoincare.GeometricExpansion

/-! Actual holomorphic Bruhat cells and their complete Kloosterman phase factors. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspMultiplicity
open scoped MatrixGroups ModularForm

lemma seed_realTranslate (n : ℕ) (s : ℝ) (z : UpperHalfPlane) :
    seed n (s +ᵥ z) = phase n s * seed n z := by
  simp_rw [seed_eq_maass]
  exact MaassPoincare.seed_realTranslate n _ s z

def rowFourierKernel {N : ℕ} (w n : ℕ) (m : ℤ) (r : PrimitiveRow N)
    {y : ℝ} (hy : 0 < y) (x : ℝ) : ℂ :=
  (seed n ∣[((2 * w : ℕ) : ℤ)] (matrixOfRow r).val) (horocyclePoint x y hy) * phase (-m) x

lemma rowFourierKernel_eq_geometric {N : ℕ} (w n : ℕ) (m : ℤ)
    (r : PrimitiveRow N) (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    rowFourierKernel w n m r hy x =
      (phase n (((matrixOfRow r).val 0 0 : ℝ) / (r.val.1 : ℝ)) *
        phase m ((r.val.2 : ℝ) / (r.val.1 : ℝ))) *
        geometricKernel w n m (r.val.1 : ℝ) (by exact_mod_cast hc.ne') hy
          (x + (r.val.2 : ℝ) / (r.val.1 : ℝ)) := by
  let g := (matrixOfRow r).val
  have hrow := matrixOfRow_bottomRow r
  have hgc : g 1 0 = r.val.1 := congrArg Prod.fst hrow
  have hgd : g 1 1 = r.val.2 := congrArg Prod.snd hrow
  have hc' : g 1 0 ≠ 0 := by rw [hgc]; exact hc.ne'
  have hseed : seed n (g • horocyclePoint x y hy) =
      phase n ((g 0 0 : ℝ) / (r.val.1 : ℝ)) *
        seed n (scaledInversion (r.val.1 : ℝ) (by exact_mod_cast hc.ne') •
          horocyclePoint (x + (r.val.2 : ℝ) / (r.val.1 : ℝ)) y hy) := by
    rw [← CuspNormalizer.realEmbedding_smul, realEmbedding_factorization g hc', mul_smul,
      mul_smul, realTranslation_smul, realTranslation_smul, seed_realTranslate]
    simp only [hgc, hgd]
    rw [← horocyclePoint_add]
  have hden : denom g (horocyclePoint x y hy) =
      (r.val.1 : ℂ) * (horocyclePoint (x + (r.val.2 : ℝ) / (r.val.1 : ℝ)) y hy : ℂ) := by
    rw [ModularGroup.denom_apply, hgc, hgd]
    apply Complex.ext <;> simp [horocyclePoint, Complex.mul_re, Complex.mul_im]
    field_simp
  unfold rowFourierKernel geometricKernel
  rw [ModularForm.SL_slash_apply, hseed, hden, phase_add]
  have hh := phase_neg_mul m ((r.val.2 : ℝ) / (r.val.1 : ℝ))
  linear_combination -(phase n ((g 0 0 : ℝ) / (r.val.1 : ℝ)) *
    seed n (scaledInversion (r.val.1 : ℝ) (by exact_mod_cast hc.ne') •
      horocyclePoint (x + (r.val.2 : ℝ) / (r.val.1 : ℝ)) y hy) *
        ((r.val.1 : ℂ) * (horocyclePoint (x + (r.val.2 : ℝ) / (r.val.1 : ℝ)) y hy : ℂ)) ^
          (-((2 * w : ℕ) : ℤ)) * phase (-m) x) * hh

lemma integral_rowFourierKernel_eq_geometric {N : ℕ} (w n : ℕ) (m : ℤ)
    (r : PrimitiveRow N) (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) :
    (∫ x : ℝ, rowFourierKernel w n m r hy x) =
      (phase n (((matrixOfRow r).val 0 0 : ℝ) / (r.val.1 : ℝ)) *
        phase m ((r.val.2 : ℝ) / (r.val.1 : ℝ))) *
        ∫ t : ℝ, geometricKernel w n m (r.val.1 : ℝ) (by exact_mod_cast hc.ne') hy t := by
  simp_rw [rowFourierKernel_eq_geometric w n m r hc hy]
  rw [integral_const_mul, integral_add_right_eq_self]

lemma rowFourierKernel_integrable {N w : ℕ} (hw : 1 ≤ w) (n : ℕ) (m : ℤ)
    (r : PrimitiveRow N) (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) :
    Integrable (rowFourierKernel w n m r hy) := by
  have hh := ((geometricKernel_integrable hw n m (r.val.1 : ℝ)
    (by exact_mod_cast hc.ne') hy).comp_add_right ((r.val.2 : ℝ) / (r.val.1 : ℝ))).const_mul
      (phase n (((matrixOfRow r).val 0 0 : ℝ) / (r.val.1 : ℝ)) *
        phase m ((r.val.2 : ℝ) / (r.val.1 : ℝ)))
  exact hh.congr (Filter.Eventually.of_forall (fun x =>
    (rowFourierKernel_eq_geometric w n m r hc hy x).symm))

/-- Every reduced primitive row supplies exactly one genuine finite-ring Kloosterman summand. -/
lemma sum_rowOfUnit_integral {N : ℕ} (q : ℕ) [NeZero q] (hN : N ∣ q) (w n : ℕ)
    (m : ℤ) {y : ℝ} (hy : 0 < y) :
    (∑ u : (ZMod q)ˣ, ∫ x : ℝ, rowFourierKernel w n m (rowOfUnit q hN u) hy x) =
      kloostermanSum q m n * ∫ t : ℝ, geometricKernel w n m (q : ℝ)
        (by exact_mod_cast NeZero.ne q) hy t := by
  calc
    _ = ∑ u : (ZMod q)ˣ,
        (phase n (((matrixOfRow (rowOfUnit q hN u)).val 0 0 : ℝ) / q) *
          phase m (((u : ZMod q).val : ℝ) / q)) *
          ∫ t : ℝ, geometricKernel w n m (q : ℝ) (by exact_mod_cast NeZero.ne q) hy t := by
      apply Finset.sum_congr rfl
      intro u hu
      have hc : 0 < (rowOfUnit q hN u).val.1 := by
        rw [rowOfUnit_first]
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      simpa only [rowOfUnit_first, rowOfUnit_second, Int.cast_natCast] using
        integral_rowFourierKernel_eq_geometric w n m (rowOfUnit q hN u) hc hy
    _ = _ := by rw [← Finset.sum_mul, sum_rowOfUnit_phase]

end

end Erdos287.HolomorphicPoincare
