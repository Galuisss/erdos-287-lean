module

public import Erdos287.MaassPoincare.MixedGeometricExpansion
public import Erdos287.MaassPoincare.RealGramKernel

/-! A single finite set of genuine mixed moduli covers both compact height supports. -/

@[expose] public section

namespace Erdos287.MaassPoincare

noncomputable section

open CuspNormalizer MeasureTheory

set_option backward.isDefEq.respectTransparency false

def mixedRealModulus {u v : ℕ} (q : MixedModulus u v) : ℝ := Real.sqrt (u : ℝ) * (v * q.val : ℕ)

lemma mixedRealModulus_one_le {u v : ℕ} (hu : 0 < u) (q : MixedModulus u v) : 1 ≤ mixedRealModulus q := by
  have hs : 1 ≤ Real.sqrt (u : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ u by exact_mod_cast hu)
  have hq : (1 : ℝ) ≤ (v * q.val : ℕ) := by exact_mod_cast q.property.1
  unfold mixedRealModulus
  nlinarith

lemma mixedRealModulus_ne_zero {u v : ℕ} (hu : 0 < u) (q : MixedModulus u v) : mixedRealModulus q ≠ 0 :=
  (lt_of_lt_of_le zero_lt_one (mixedRealModulus_one_le hu q)).ne'

def mixedKloostermanSum {u v : ℕ} (q : MixedModulus u v) (n m : ℤ) : ℂ :=
  kloostermanSum (v * q.val) m
    (n * ((((ZMod.unitOfIsCoprime (u : ℤ) q.property.2)⁻¹ : (ZMod (v * q.val))ˣ) : ZMod (v * q.val)).val : ℕ))

def mixedActiveModuli (u v : ℕ) (b c : ℝ) : Set (MixedModulus u v) :=
  {q | b * c * mixedRealModulus q ^ 2 ≤ 1}

lemma finite_mixedActiveModuli {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (mixedActiveModuli u v b c).Finite := by
  obtain ⟨R, hR⟩ := exists_nat_gt (1 / (b * c))
  apply Set.Finite.of_injOn (f := fun q : MixedModulus u v => q.val) (t := Set.Iio R)
  · intro q hq
    change b * c * mixedRealModulus q ^ 2 ≤ 1 at hq
    have hs : 1 ≤ Real.sqrt (u : ℝ) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ u by exact_mod_cast hu)
    have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
    have hq0 : (0 : ℝ) ≤ q.val := Nat.cast_nonneg _
    have hqv : (q.val : ℝ) ≤ ((v * q.val : ℕ) : ℝ) := by push_cast; nlinarith
    have hqvr : ((v * q.val : ℕ) : ℝ) ≤ mixedRealModulus q := by
      unfold mixedRealModulus
      nlinarith [(Nat.cast_nonneg (v * q.val) : (0 : ℝ) ≤ (v * q.val : ℕ))]
    have hreal := mixedRealModulus_one_le hu q
    have hsq : (q.val : ℝ) ≤ mixedRealModulus q ^ 2 := by nlinarith [hqv.trans hqvr]
    have hbound : (q.val : ℝ) ≤ 1 / (b * c) := by
      apply (le_div_iff₀ (mul_pos hb hc)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hsq (mul_pos hb hc).le]
    exact_mod_cast hbound.trans_lt hR
  · exact Subtype.val_injective.injOn
  · exact Set.finite_Iio R

def mixedActiveModuliFinset {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Finset (MixedModulus u v) := (finite_mixedActiveModuli hu hv hb hc).toFinset

lemma mixed_geometric_kernel_zero_of_inactive {u v : ℕ} (hu : 0 < u) (n m : ℤ) (φ : ℝ → ℂ)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hcut : ∀ y, φ y ≠ 0 → c ≤ y)
    (q : MixedModulus u v) (hq : q ∉ mixedActiveModuli u v b c) {y : ℝ} (hyb : b ≤ y) (t : ℝ) :
    geometricFourierKernel n m φ (mixedRealModulus q) (mixedRealModulus_ne_zero hu q) (hb.trans_le hyb) t = 0 := by
  have hh : 1 < b * c * mixedRealModulus q ^ 2 := lt_of_not_ge hq
  have hhigh : 1 < c * mixedRealModulus q ^ 2 * y := by
    have hmul := mul_le_mul_of_nonneg_left hyb (mul_nonneg hc.le (sq_nonneg (mixedRealModulus q)))
    nlinarith
  exact geometricFourierKernel_eq_zero_of_high n m φ hc hcut _ _ _ hhigh t

theorem fourierCoefficient_series_mixed_geometric_finite {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hcut : ∀ y, φ y ≠ 0 → c ≤ y) {y : ℝ} (hyb : b ≤ y) :
    fourierCoefficient (fun z => series (u * v) n φ (w.element (by omega) • z)) m (hb.trans_le hyb) =
      ∑ q ∈ mixedActiveModuliFinset (by omega : 0 < u) hv hb hc,
        mixedKloostermanSum q n m * ∫ t : ℝ,
          geometricFourierKernel n m φ (mixedRealModulus q) (mixedRealModulus_ne_zero (by omega) q) (hb.trans_le hyb) t := by
  rw [fourierCoefficient_series_mixed_geometric w hu hv n m hφ hc hcut]
  apply tsum_eq_sum
  intro q hq
  have hi : q ∉ mixedActiveModuli u v b c := by
    simpa only [mixedActiveModuliFinset, Set.Finite.mem_toFinset] using hq
  have he := mixed_geometric_kernel_zero_of_inactive (by omega : 0 < u) n m φ hb hc hcut q hi hyb
  simp only [mixedRealModulus] at he
  simp_rw [he]
  simp

end
end Erdos287.MaassPoincare
