import Erdos287.RootDistributionReduction.TypeIProductWindow
import Erdos287.RootDistributionReduction.HBShortEnergy
import Erdos287.RootDistributionReduction.CanonicalPoissonBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def hbTypeIRootRow {ι : Type*} (S : Finset ι) (C : ι → ℂ) (q : ℕ) [NeZero q] (c : ι → ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (L R X Y : ℕ) : ℂ := by
  classical
  exact ∑ a ∈ S, C a * ∑ v ∈ V, β v *
    ((∑ u ∈ Ioc L R, if u * v ∈ Ioc X Y then
      hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u *
        typeIResidueTest q (c a) v (u : ℤ) else 0 : ℝ) : ℂ)

/-- The actual sharp product window and the full short convolution cost
only their L1 mass against each genuine canonical root column. -/
theorem hbTypeIRootRow_bound {ι : Type*} (S : Finset ι) (C : ι → ℂ) (q : ℕ) [NeZero q]
    (c : ι → ℕ) (hc : ∀ a ∈ S, (c a).Coprime q) (V : Finset ℕ) (β : ℕ → ℂ)
    (hV : ∀ v ∈ V, 0 < v) {σ : ℝ} {block j : ℕ} (hj : 1 ≤ j)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI σ block j box) (L R X Y : ℕ) (hL : 1 ≤ L) :
    ‖hbTypeIRootRow S C q c V β σ block j box L R X Y‖ ≤
      (∑ a ∈ S, ‖C a‖) * (∑ v ∈ V, ‖β v‖) * (4 * (1 + Real.log R)) := by
  classical
  have hlog : 0 ≤ 4 * (1 + Real.log R) := by have hh := Real.log_natCast_nonneg R; linarith
  have hinner (a : ι) (ha : a ∈ S) (v : ℕ) (hv : v ∈ V) :
      ‖((∑ u ∈ Ioc L R, if u * v ∈ Ioc X Y then
        hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u *
          typeIResidueTest q (c a) v (u : ℤ) else 0 : ℝ) : ℂ)‖ ≤ 4 * (1 + Real.log R) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hb_typeI_product_window_bound hj box hI q (c a) v L R X Y (hc a ha) (hV v hv) hL
  unfold hbTypeIRootRow
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ a ∈ S, ‖C a‖ * ((∑ v ∈ V, ‖β v‖) * (4 * (1 + Real.log R))) := by
      apply sum_le_sum
      intro a ha
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ v ∈ V, ‖β v‖ * (4 * (1 + Real.log R)) := by
          apply sum_le_sum
          intro v hv
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hinner a ha v hv) (norm_nonneg _)
        _ = _ := (sum_mul _ _ _).symm
    _ = _ := by rw [← sum_mul]; ring

attribute [local irreducible] sieveDimension M26

theorem hb_short_l1_power_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N α : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hα : α ≤ 3)
    {B T₀ : ℕ} (hB : 0 < B) (hT₀N : (T₀ : ℝ) ≤ 10 * N)
    (hBT : B ≤ A.primeForm (e (.inl 0)) T₀) (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (a : ℕ) (V : Finset ℕ)
    (hV : ∀ v ∈ V, 0 < v ∧ (v : ℝ) ≤ N ^ α) :
    (∑ v ∈ V, ‖(dyadicArithmeticFactor (hbBoxRight U j box selection) a v : ℂ)‖) ≤
      N ^ (α + 2 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hpow : N ^ α ≤ N ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast N 3]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hα
  have hn (v : ℕ) (hv : v ∈ V) :
      ‖(dyadicArithmeticFactor (hbBoxRight U j box selection) a v : ℂ)‖ ≤ N ^ (2 / (10 : ℝ) ^ 18) :=
    hb_left_coefficient_uniform_M26 A hD hN _ hB hT₀N hBT U j hj hj4 box hbox selectionᶜ a v
      (hV v hv).1 ((hV v hv).2.trans hpow)
  have hc : (V.card : ℝ) ≤ N ^ α := positive_nat_finset_card_le V (by positivity) hV
  calc
    _ ≤ ∑ _v ∈ V, N ^ (2 / (10 : ℝ) ^ 18) := sum_le_sum hn
    _ = (V.card : ℝ) * N ^ (2 / (10 : ℝ) ^ 18) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N ^ α * N ^ (2 / (10 : ℝ) ^ 18) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := (Real.rpow_add hN0 _ _).symm

end

end Erdos287.PairPrimeMoment
