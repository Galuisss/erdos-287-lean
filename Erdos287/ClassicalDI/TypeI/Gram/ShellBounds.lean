import Erdos287.ClassicalDI.TypeI.Gram.Active
import Erdos287.ClassicalDI.TypeI.Geometry

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open Finset Erdos287.PairPrimeMoment Erdos287.DIMellin CorrectedBound

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem nativeSignedSource_sq_M0 {x θ ξ ρ m : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (h : Payment.TypeIRegion θ ξ ρ m)
    (hm : m ≤ θ + ξ + 1 / 100) (g : PhysicalScales x θ ξ ρ m)
    (u : ℕ+) (hu : u ∈ typeISecondWindowPNats g.U)
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ζ : ℝ) (R H : Finset ℕ)
    (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) (jv jw : ℕ) (negative : Bool)
    (hV : g.V = secondHWindowScale jv) (hT : g.T = secondHWindowScale jw) :
    ‖nativeSignedSource f d R₀ H₀ ζ R H F α β A g.D g.C u jv negative jw‖ ^ 2 ≤
      Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 10 * DITail.omega) *
        correctedKSq g.U g.V g.T g.C g.D *
          typeIFirstCoefficientEnergy f d R₀ H₀ ζ
            (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F α β ×ˢ
              typeIFirstRowCarrier R H F α β) A) A := by
  have hh := g.native_bound hx h hm negative u hu f d R₀ H₀ ζ R H F α β A
  simpa only [nativeSignedSource, hV, hT] using hh

theorem nativeSignedClass_min_sq_M0 {x θ ξ ρ m : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (h : Payment.TypeIRegion θ ξ ρ m)
    (hm : m ≤ θ + ξ + 1 / 100) (g : PhysicalScales x θ ξ ρ m)
    (u : ℕ+) (hu : u ∈ typeISecondWindowPNats g.U)
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (d : ℕ) (hd : 0 < d) (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (R₀ H₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hFR : F ≤ R₀) (hH₀ : 0 < H₀) (hFH : F * H₀ ≤ R₀)
    (A : ℤ) (hA : A ≠ 0) (ζ : ℝ) (jv jw : ℕ) (negative : Bool)
    (hV : g.V = secondHWindowScale jv) (hT : g.T = secondHWindowScale jw)
    (hscale : ((d ^ 2 * (2 * R₀) * (2 * R₀) : ℕ) : ℝ) ≤ x ^ (3 : ℕ)) :
    (((min F H.card : ℕ) : ℝ) / F *
      ∑ α : ZMod F, ∑ β : ZMod F,
        ‖nativeSignedSource f d R₀ H₀ ζ R H F α β A g.D g.C u jv negative jw‖) ^ 2 ≤
      8 * Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 16 * DITail.omega) *
        correctedKSq g.U g.V g.T g.C g.D * (R₀ : ℝ) ^ 2 * H₀ ^ 2 *
          ((min F H.card : ℕ) : ℝ) ^ 2 / (F : ℝ) ^ 2 := by
  let μ : ℝ := ((min F H.card : ℕ) : ℝ)
  let E := ∑ α : ZMod F, ∑ β : ZMod F,
    typeIFirstCoefficientEnergy f d R₀ H₀ ζ
      (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F α β ×ˢ typeIFirstRowCarrier R H F α β) A) A
  let K := Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 10 * DITail.omega) *
    correctedKSq g.U g.V g.T g.C g.D
  have hx0 := Threshold.pos_of_quarter_le hx
  have hF0 : (0 : ℝ) < F := by exact_mod_cast NeZero.pos F
  have hμ : 0 ≤ μ := by dsimp only [μ]; exact Nat.cast_nonneg _
  have hE : 0 ≤ E := by
    apply sum_nonneg
    intro α _
    apply sum_nonneg
    intro β _
    unfold typeIFirstCoefficientEnergy
    positivity
  have hK : 0 ≤ K := by
    obtain ⟨hV1, hC1, hD1, _, _, _, _, _, _, _⟩ := g.length_bounds hx h hm
    exact mul_nonneg (mul_nonneg Threshold.spectralConstant_pos.le (Real.rpow_nonneg hx0.le _))
      (correctedKSq_nonneg (zero_lt_one.trans g.unit_lower).le (zero_le_one.trans hV1)
        (zero_le_one.trans g.determinant_lower) (zero_le_one.trans hC1) (zero_le_one.trans hD1))
  have hcs := class_norm_sum_sq_le R H F
    (fun α β => nativeSignedSource f d R₀ H₀ ζ R H F α β A g.D g.C u jv negative jw)
    (fun α β hnot => nativeSignedSource_zero_of_not_support f d R₀ H₀ ζ R H F α β A g.D g.C u jv negative jw hnot)
  have he := sum_le_sum (s := (univ : Finset (ZMod F))) (fun α _ =>
    sum_le_sum (s := (univ : Finset (ZMod F))) (fun β _ =>
      nativeSignedSource_sq_M0 hx h hm g u hu f d R₀ H₀ ζ R H F α β A jv jw negative hV hT))
  have hbase : (∑ α : ZMod F, ∑ β : ZMod F,
      ‖nativeSignedSource f d R₀ H₀ ζ R H F α β A g.D g.C u jv negative jw‖) ^ 2 ≤
      ((F : ℝ) * μ) * (K * E) := by
    apply hcs.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [E, K, mul_sum] using he
  have hw := nativeFirstMass_weighted_M0 hx f hf R H F R₀ H₀ hR hH hFR hH₀ hFH d hd A hA ζ hscale
  have hweighted := mul_le_mul_of_nonneg_left hbase (sq_nonneg (μ / F))
  have hweighted' :
      (μ / F * ∑ α : ZMod F, ∑ β : ZMod F,
        ‖nativeSignedSource f d R₀ H₀ ζ R H F α β A g.D g.C u jv negative jw‖) ^ 2 ≤
      μ ^ 2 * K * (μ / F * E) := by
    convert hweighted using 1 <;> field_simp <;> ring
  apply hweighted'.trans
  have hh := mul_le_mul_of_nonneg_left hw (mul_nonneg (sq_nonneg μ) hK)
  rw [show x ^ (30 * IntervalMean.d + 16 * DITail.omega) =
      x ^ (30 * IntervalMean.d + 10 * DITail.omega) * x ^ (6 * DITail.omega) by
        rw [← Real.rpow_add hx0]; congr 1; ring]
  dsimp only [K, μ, E] at hh ⊢
  convert hh using 1 <;> norm_num only [DITail.omega] <;> ring

end

end Erdos287.ClassicalDI.TypeI.Gram
