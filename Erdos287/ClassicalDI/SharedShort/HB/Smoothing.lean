import Erdos287.RootDistributionReduction.TypeIISharedShort.Smoothing.HBSupport
import Erdos287.ClassicalDI.TypeI.Smoothing.Box
import Erdos287.RootDistributionReduction.TypeIISharedShort.Smoothing.Finite
import Erdos287.RootDistributionReduction.TypeIISharedShort.Smoothing.ProductError
import Erdos287.RootDistributionReduction.TypeIISharedShort.Smoothing.Budget

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 blockSize
set_option maxHeartbeats 900000

def point {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (sigma : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (p : ℕ × ℕ) : ℂ :=
  (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection sigma block j box) p.1 : ℂ) *
    (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection sigma block j box) p.2 : ℂ) *
      TypeI.actualUnitPointOnPairs A e N hN f P (p.1 * p.2)

def productSmooth {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (sigma : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (r : ℕ) (w : ℝ) (X Y : ℕ) : ℂ :=
  ∑ p ∈ productPairDomain (dyadicSlice (Ioc X Y) block),
    point A e N hN f P sigma block j box p *
      (typeILongCutoff r w (hbWindowLower X block) (hbWindowUpper Y block) (p.1 * p.2) : ℂ)

theorem productSmoothing_error {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (sigma : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (r : ℕ) (w : ℝ) (X Y : ℕ) :
    TypeI.actualUnitHBBoxOnPairs A e N hN f P sigma block j box X Y -
      productSmooth A e N hN f P sigma block j box r w X Y =
      ∑ p ∈ productPairDomain (dyadicSlice (Ioc X Y) block),
        point A e N hN f P sigma block j box p *
          (typeILongError r w (hbWindowLower X block) (hbWindowUpper Y block) (p.1 * p.2) : ℂ) := by
  rw [TypeI.actualUnitHBBoxOnPairs_eq_points]
  change (∑ p ∈ productPairDomain (dyadicSlice (Ioc X Y) block), point A e N hN f P sigma block j box p) - _ = _
  unfold productSmooth
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  have hwindow := (mem_hbWindow_iff X Y block (p.1 * p.2)).mp (mem_productPairDomain.mp hp).2.2
  simp only [typeILongError, ite_eq_left hwindow, Complex.ofReal_sub, Complex.ofReal_one, Nat.cast_mul]
  ring

theorem point_bound_M0 {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ H)
    (hH : H + 1 ≤ sieveDimension) (hH' : H + 1 ≤ 3000000000000000000)
    (T : Finset ℕ) (hT : ∀ q ∈ T, 0 < q ∧ (q : ℝ) ≤ N)
    (P : Finset (ℕ × ℕ))
    (hP : P ⊆ T ×ˢ retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (R X Y : ℕ) (hRN : (R : ℝ) ≤ 40 * N) (hYT : Y ≤ A.primeForm (e (.inl 0)) R)
    (hendpoint : (A.primeForm (e (.inl 0)) R : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (sigma : ℝ) (block j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length
      (A.primeForm (e (.inl 0)) R)) (p : ℕ × ℕ)
    (hp : p ∈ productPairDomain (dyadicSlice (Ioc X Y) block)) :
    ‖point A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f P sigma block j box p‖ ≤
      N ^ (8 / (10 : ℝ) ^ 18) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hB0 : 0 < A.primeForm (e (.inl 0)) R := (Nat.zero_le R).trans_lt (primeForm_gt_variable A _ _)
  have hY : (Y : ℝ) ≤ N ^ (3 : ℕ) :=
    (show (Y : ℝ) ≤ A.primeForm (e (.inl 0)) R by exact_mod_cast hYT).trans
      (hendpoint.trans ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_natCast N 3)))
  have hd := mem_productPairDomain.mp hp
  have hcoord := productPairDomain_coord_bounds
    (fun m (hm : m ∈ dyadicSlice (Ioc X Y) block) => (mem_Ioc.mp (mem_filter.mp hm).1).2) hp
  have huN : (p.1 : ℝ) ≤ N ^ (3 : ℕ) := (show (p.1 : ℝ) ≤ Y by exact_mod_cast hcoord.1).trans hY
  have hvN : (p.2 : ℝ) ≤ N ^ (3 : ℕ) := (show (p.2 : ℝ) ≤ Y by exact_mod_cast hcoord.2).trans hY
  have hbeta := TypeI.hb_right_plain_uniform_M0 hN hB0 hendpoint (dyadicHBCutoff block) j hj hj4 box hbox
    (hbBoxOuterSelection sigma block j box) p.2 hd.2.1 hvN
  have halpha : ‖(hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection sigma block j box) p.1 : ℂ)‖ ≤
      N ^ (2 / (10 : ℝ) ^ 18) := by
    simpa only [hbBoxRight, hbBoxLeft, compl_compl] using
      TypeI.hb_right_plain_uniform_M0 hN hB0 hendpoint (dyadicHBCutoff block) j hj hj4 box hbox
        (hbBoxOuterSelection sigma block j box)ᶜ p.1 hd.1 huN
  have hpoint := TypeI.actualUnitPointOnPairs_bound_M0 A e hD hN f hf hH hH' T hT P hP (p.1 * p.2) R
    (Nat.mul_pos hd.1 hd.2.1) ((mem_Ioc.mp (mem_filter.mp hd.2.2).1).2.trans hYT) hRN
  simp only [point, norm_mul]
  calc
    _ ≤ N ^ (2 / (10 : ℝ) ^ 18) * N ^ (2 / (10 : ℝ) ^ 18) * N ^ (4 / (10 : ℝ) ^ 18) :=
      mul_le_mul (mul_le_mul halpha hbeta (norm_nonneg _) (by positivity)) hpoint (norm_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring

theorem productSmoothing_norm_M0 {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ H)
    (hH : H + 1 ≤ sieveDimension) (hH' : H + 1 ≤ 3000000000000000000)
    (T : Finset ℕ) (hT : ∀ q ∈ T, 0 < q ∧ (q : ℝ) ≤ N)
    (P : Finset (ℕ × ℕ))
    (hP : P ⊆ T ×ˢ retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (R X Y : ℕ) (hRN : (R : ℝ) ≤ 40 * N) (hYT : Y ≤ A.primeForm (e (.inl 0)) R)
    (hendpoint : (A.primeForm (e (.inl 0)) R : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (sigma : ℝ) (block j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length
      (A.primeForm (e (.inl 0)) R)) (r : ℕ) {w : ℝ} (hw : 0 < w) :
    let B := typeIISharedHBShortUpper (dyadicHBCutoff block) j box (hbBoxOuterSelection sigma block j box)
    ‖TypeI.actualUnitHBBoxOnPairs A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f P sigma block j box X Y -
      productSmooth A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f P sigma block j box r w X Y‖ ≤
      N ^ (8 / (10 : ℝ) ^ 18) * (2 * (w + 1) * (1 + Real.log B) + 2 * B) := by
  let B := typeIISharedHBShortUpper (dyadicHBCutoff block) j box (hbBoxOuterSelection sigma block j box)
  have hB : 1 ≤ B := typeIISharedHBShortUpper_pos _ _ _ _
  have hC : 0 ≤ N ^ (8 / (10 : ℝ) ^ 18) := Real.rpow_nonneg (Threshold.pos_of_quarter_le hN).le _
  rw [productSmoothing_error]
  apply (typeIIShared_finite_error_bound
    (productPairDomain (dyadicSlice (Ioc X Y) block)) (Icc 1 Y) (Icc 1 B)
    (point A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f P sigma block j box)
    (fun p => typeILongError r w (hbWindowLower X block) (hbWindowUpper Y block) (p.1 * p.2)) hC
    (fun p hp => point_bound_M0 A e hD hN f hf hH hH' T hT P hP R X Y hRN hYT hendpoint
      sigma block j hj hj4 box hbox p hp)
    (by
      intro p hp hFp _he
      have hd := mem_productPairDomain.mp hp
      have hcoord := productPairDomain_coord_bounds
        (fun m (hm : m ∈ dyadicSlice (Ioc X Y) block) => (mem_Ioc.mp (mem_filter.mp hm).1).2) hp
      have hbetaC : (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection sigma block j box) p.2 : ℂ) ≠ 0 := by
        intro hbeta
        apply hFp
        simp only [point, hbeta, mul_zero, zero_mul]
      have hbetaR : hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection sigma block j box) p.2 ≠ 0 := by
        intro hbeta
        exact hbetaC (by rw [hbeta, Complex.ofReal_zero])
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨hd.1, hcoord.1⟩,
        mem_Icc.mpr ⟨hd.2.1, typeIISharedHBShortUpper_support _ _ _ _ hbetaR⟩⟩)).trans
  exact mul_le_mul_of_nonneg_left
    (typeIIShared_product_error_mass r hw (hbWindowLower X block) (hbWindowUpper Y block)
      (Icc 1 Y) (Icc 1 B) hB (Subset.refl _)) hC

theorem productSmoothing_power_M0 {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ H)
    (hH : H + 1 ≤ sieveDimension) (hH' : H + 1 ≤ 3000000000000000000)
    (T : Finset ℕ) (hT : ∀ q ∈ T, 0 < q ∧ (q : ℝ) ≤ N)
    (P : Finset (ℕ × ℕ))
    (hP : P ⊆ T ×ˢ retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (R X Y : ℕ) (hRN : (R : ℝ) ≤ 40 * N) (hY : 0 < Y) (hYT : Y ≤ A.primeForm (e (.inl 0)) R)
    (hendpoint : (A.primeForm (e (.inl 0)) R : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (sigma : ℝ) (block j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length
      (A.primeForm (e (.inl 0)) R)) (r : ℕ)
    (hB : (typeIISharedHBShortUpper (dyadicHBCutoff block) j box
      (hbBoxOuterSelection sigma block j box) : ℝ) ≤ N ^ (1 / 2 : ℝ)) :
    ‖TypeI.actualUnitHBBoxOnPairs A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f P sigma block j box X Y -
      productSmooth A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f P sigma block j box r
        (typeILongWidth N Y) X Y‖ ≤ N ^ (1 - typeISmoothingExponent / 2) := by
  have hh := productSmoothing_norm_M0 A e hD hN f hf hH hH' T hT P hP R X Y hRN hYT hendpoint
    sigma block j hj hj4 box hbox r (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) hY)
  have hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
    (show (Y : ℝ) ≤ A.primeForm (e (.inl 0)) R by exact_mod_cast hYT).trans hendpoint
  exact hh.trans (typeIIShared_product_smoothing_budget_M26 (Threshold.legacy_quarter_le hN) Y _ hYN hB)

end
end Erdos287.ClassicalDI.SharedShort.HB
