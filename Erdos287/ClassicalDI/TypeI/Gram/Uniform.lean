import Erdos287.ClassicalDI.TypeI.Gram.Decomposition
import Erdos287.ClassicalDI.TypeI.Gram.ShellBounds
import Erdos287.ClassicalDI.TypeI.Gram.KMonotone
import Erdos287.ClassicalDI.TypeI.Geometry.Shells

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open Finset Erdos287.PairPrimeMoment Erdos287.DIMellin CorrectedBound

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

def nativeKCap {x θ ξ ρ m : ℝ} (g : FixedScales x θ ξ ρ m) : ℝ :=
  correctedKSq g.U (4 * g.R ^ 2) (2 * g.Wcap) g.C g.D

def nativeOffDiagonalSquare {x θ ξ ρ m : ℝ} (g : FixedScales x θ ξ ρ m) (R₀ H₀ : ℕ) : ℝ :=
  8 * Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 16 * DITail.omega) *
    nativeKCap g * (R₀ : ℝ) ^ 2 * H₀ ^ 2

def nativeGramCost {x θ ξ ρ m : ℝ} (g : FixedScales x θ ξ ρ m) (R₀ H₀ Jv Jw : ℕ) : ℝ :=
  100 * g.C * g.D * x ^ (3 * DITail.omega) * R₀ * H₀ +
    (2 * (Jv + 1 : ℕ) * (Jw + 1 : ℕ)) * Real.sqrt (nativeOffDiagonalSquare g R₀ H₀)

theorem nativeSignedClass_uniform_sq_M0 {x θ ξ ρ m : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (h : Payment.TypeIRegion θ ξ ρ m)
    (hm : m ≤ θ + ξ + 1 / 100) (g : FixedScales x θ ξ ρ m) (hWcap : 1 ≤ g.Wcap)
    (u : ℕ+) (hu : u ∈ typeISecondWindowPNats g.U)
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (d : ℕ) (hd : 0 < d) (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (R₀ H₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hFR : F ≤ R₀) (hH₀ : 0 < H₀) (hFH : F * H₀ ≤ R₀)
    (hRphys : g.R = (d : ℝ) * R₀)
    (A : ℤ) (hA : A ≠ 0) (ζ : ℝ) (Jv Jw : ℕ) (s : ℕ × Bool × ℕ)
    (hs : s ∈ nativeShells d R Jv Jw) (hJw : secondHWindowScale Jw ≤ 2 * g.Wcap)
    (hscale : ((d ^ 2 * (2 * R₀) * (2 * R₀) : ℕ) : ℝ) ≤ x ^ (3 : ℕ)) :
    (((min F H.card : ℕ) : ℝ) / F * classSignedSource f d R₀ H₀ ζ R H F A g.D g.C u s) ^ 2 ≤
      nativeOffDiagonalSquare g R₀ H₀ := by
  have hs' := mem_product.mp hs
  have hv := activeModulusIndices_bounds hR hs'.1
  rw [← hRphys] at hv
  have hjw : s.2.2 ≤ Jw := Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hs'.2).2)
  have ht : secondHWindowScale s.2.2 ≤ 2 * g.Wcap :=
    (secondHWindowScale_mono hjw).trans hJw
  let gs := g.shell hx (secondHWindowScale s.1) (secondHWindowScale s.2.2)
    hv.1 hv.2 (secondHWindowScale_one_le s.2.2) ht
  have hh := nativeSignedClass_min_sq_M0 hx h hm gs u hu f hf d hd R H F R₀ H₀ hR hH hFR hH₀ hFH
    A hA ζ s.1 s.2.2 s.2.1 rfl rfl hscale
  have hlen := gs.length_bounds hx h hm
  have hKg : 0 ≤ correctedKSq gs.U gs.V gs.T gs.C gs.D :=
    correctedKSq_nonneg (zero_lt_one.trans gs.unit_lower).le (zero_le_one.trans hlen.1)
      (zero_le_one.trans gs.determinant_lower) (zero_le_one.trans hlen.2.1) (zero_le_one.trans hlen.2.2.1)
  have hKcap : correctedKSq gs.U gs.V gs.T gs.C gs.D ≤ nativeKCap g :=
    correctedKSq_mono (zero_lt_one.trans gs.unit_lower).le (zero_le_one.trans hlen.1)
      (zero_le_one.trans gs.determinant_lower) (zero_le_one.trans hlen.2.1) (zero_le_one.trans hlen.2.2.1)
      le_rfl hv.2 ht le_rfl le_rfl
  have hF0 : (0 : ℝ) < F := by exact_mod_cast NeZero.pos F
  have hμ : ((min F H.card : ℕ) : ℝ) ≤ F := by exact_mod_cast min_le_left F H.card
  have hr : ((min F H.card : ℕ) : ℝ) ^ 2 / (F : ℝ) ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hF0)).mpr (pow_le_pow_left₀ (Nat.cast_nonneg _) hμ 2)
  have hprod := mul_le_mul hKcap hr (div_nonneg (sq_nonneg _) (sq_nonneg _)) (hKg.trans hKcap)
  have hscalar : 0 ≤ 8 * Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 16 * DITail.omega) *
      (R₀ : ℝ) ^ 2 * H₀ ^ 2 := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Threshold.spectralConstant_pos.le)
      (Real.rpow_nonneg (Threshold.pos_of_quarter_le hx).le _)) (sq_nonneg _)) (sq_nonneg _)
  have hh' := mul_le_mul_of_nonneg_left hprod hscalar
  apply hh.trans
  change _ ≤ nativeOffDiagonalSquare g R₀ H₀
  dsimp only [nativeOffDiagonalSquare]
  convert hh' using 1 <;> ring

end

end Erdos287.ClassicalDI.TypeI.Gram
