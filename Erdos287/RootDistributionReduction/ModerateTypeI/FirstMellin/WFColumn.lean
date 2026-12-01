import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.Budget
import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.FiniteCauchy
import Erdos287.RootDistributionReduction.ModerateTypeI.PhaseSquare

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def typeIFirstMellinColumn (f : ArithmeticFunction ℂ) (d : ℕ) (R H ξ : ℝ) (r h : ℕ) : ℂ :=
  squarefreeArithmeticFactor f (d * r) * ((R / (r : ℝ) : ℝ) : ℂ) *
    geometricMellinPhase (-ξ) ((r : ℝ) / R) * geometricMellinPhase ξ ((h : ℝ) / H)

def typeIFirstRowCarrier (R H : Finset ℕ) (F : ℕ) [NeZero F] (a b : ZMod F) : Finset (ℕ × ℕ) :=
  (R ×ˢ H).filter (fun p ↦ (p.1 : ZMod F) = a ∧ (p.2 : ZMod F) = b)

def typeIFirstNativeModulus (d : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ := d ^ 2 * p.1.1 * p.2.1

def typeIFirstNativeFrequency (A : ℤ) (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
  A * ((p.1.2 : ℤ) * p.2.1 - (p.2.2 : ℤ) * p.1.1)

def typeIFirstNativeFibre (R H : Finset ℕ) (F : ℕ) [NeZero F] (a b : ZMod F) (d : ℕ)
    (A : ℤ) (v : ℕ) (w : ℤ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b).filter
    (fun p ↦ typeIFirstNativeModulus d p = v ∧ typeIFirstNativeFrequency A p = w)

def typeIFirstNativeB (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (a b : ZMod F) (A : ℤ) (v : ℕ) (w : ℤ) : ℂ :=
  ∑ p ∈ typeIFirstNativeFibre R H F a b d A v w,
    typeIFirstMellinColumn f d R₀ H₀ ξ p.1.1 p.1.2 *
      star (typeIFirstMellinColumn f d R₀ H₀ ξ p.2.1 p.2.2)

theorem typeIFirstMellinColumn_norm_le (f : ArithmeticFunction ℂ) (d : ℕ) (R H ξ : ℝ) (r h : ℕ)
    (hR : 0 ≤ R) (hr : 0 < r) (hRr : R ≤ r) :
    ‖typeIFirstMellinColumn f d R H ξ r h‖ ≤ ‖squarefreeArithmeticFactor f (d * r)‖ := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hratio : 0 ≤ R / (r : ℝ) := div_nonneg hR hr0.le
  have hratio1 : R / (r : ℝ) ≤ 1 := (div_le_one hr0).mpr hRr
  simp only [typeIFirstMellinColumn, norm_mul, geometricMellinPhase_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hratio]
  exact mul_le_of_le_one_right (norm_nonneg _) hratio1

attribute [local irreducible] sieveDimension M26

theorem typeIFirstMellinColumn_norm_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (d : ℕ) (hd : 0 < d) (R H ξ : ℝ) (r h : ℕ) (hR : 0 ≤ R) (hr : 0 < r)
    (hRr : R ≤ r) (hdrN : ((d * r : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) :
    ‖typeIFirstMellinColumn f d R H ξ r h‖ ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
  (typeIFirstMellinColumn_norm_le f d R H ξ r h hR hr hRr).trans
    (actual_wf_factor_uniform_M26 hN f hf (Nat.mul_pos hd hr) hdrN)

theorem typeIFirstNativeB_energy_card_bound_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6)) (d : ℕ) (hd : 0 < d)
    (R₀ H₀ ξ : ℝ) (hR₀ : 0 ≤ R₀) (R H : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r ∧ R₀ ≤ r ∧ ((d * r : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (F : ℕ) [NeZero F] (a b : ZMod F) (A : ℤ) (v : ℕ) (w : ℤ) :
    ‖typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v w‖ ^ 2 ≤
      ((typeIFirstNativeFibre R H F a b d A v w).card : ℝ) ^ 2 * N ^ (4 / (10 : ℝ) ^ 18) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hp (p : (ℕ × ℕ) × (ℕ × ℕ)) (hp : p ∈ typeIFirstNativeFibre R H F a b d A v w) :
      ‖typeIFirstMellinColumn f d R₀ H₀ ξ p.1.1 p.1.2 *
        star (typeIFirstMellinColumn f d R₀ H₀ ξ p.2.1 p.2.2)‖ ^ 2 ≤ N ^ (4 / (10 : ℝ) ^ 18) := by
    have hh := mem_product.mp (mem_filter.mp hp).1
    have hr₁ := hR p.1.1 (mem_product.mp (mem_filter.mp hh.1).1).1
    have hr₂ := hR p.2.1 (mem_product.mp (mem_filter.mp hh.2).1).1
    have h₁ := typeIFirstMellinColumn_norm_M26 hN f hf d hd R₀ H₀ ξ p.1.1 p.1.2 hR₀ hr₁.1 hr₁.2.1 hr₁.2.2
    have h₂ := typeIFirstMellinColumn_norm_M26 hN f hf d hd R₀ H₀ ξ p.2.1 p.2.2 hR₀ hr₂.1 hr₂.2.1 hr₂.2.2
    rw [norm_mul, norm_star]
    calc
      _ ≤ (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18)) ^ 2 := by gcongr
      _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_mul_natCast hN0.le]; congr 1; ring
  have hcs := finite_weighted_cauchy (typeIFirstNativeFibre R H F a b d A v w) (fun _ ↦ (1 : ℂ))
    (fun p ↦ typeIFirstMellinColumn f d R₀ H₀ ξ p.1.1 p.1.2 * star (typeIFirstMellinColumn f d R₀ H₀ ξ p.2.1 p.2.2))
  simp only [one_mul, norm_one, sum_const, nsmul_eq_mul, mul_one] at hcs
  exact hcs.trans (by
    calc
      _ ≤ ((typeIFirstNativeFibre R H F a b d A v w).card : ℝ) *
          ∑ _p ∈ typeIFirstNativeFibre R H F a b d A v w, N ^ (4 / (10 : ℝ) ^ 18) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hp) (Nat.cast_nonneg _)
      _ = _ := by simp; ring)

end

end Erdos287.PairPrimeMoment
