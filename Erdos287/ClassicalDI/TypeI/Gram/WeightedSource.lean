import Erdos287.ClassicalDI.TypeI.Gram.Uniform

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open Finset Erdos287.PairPrimeMoment Erdos287.DIMellin

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem weighted_cutoffClassSource_bound_M0 {x θ ξ ρ m : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (h : Payment.TypeIRegion θ ξ ρ m)
    (hm : m ≤ θ + ξ + 1 / 100) (g : FixedScales x θ ξ ρ m)
    (hD : 1 ≤ g.D) (hC : 1 ≤ g.C) (hWcap : 1 ≤ g.Wcap)
    (u : ℕ+) (hu : u ∈ typeISecondWindowPNats g.U)
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (d : ℕ) (hd : 0 < d) (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (R₀ H₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hFR : F ≤ R₀) (hH₀ : 0 < H₀) (hFH : F * H₀ ≤ R₀)
    (hRphys : g.R = (d : ℝ) * R₀)
    (hscale : ((d ^ 2 * (2 * R₀) * (2 * R₀) : ℕ) : ℝ) ≤ x ^ (3 : ℕ))
    (hrow : ∀ r ∈ R, 0 < r ∧ ((d * r : ℕ) : ℝ) ≤ x ^ (3 : ℕ))
    (hHpos : ∀ h ∈ H, 0 < h) (hprod : ∀ r ∈ R, ∀ h ∈ H, ((r * h : ℕ) : ℝ) ≤ x ^ (3 : ℕ))
    (A : ℤ) (hA : A ≠ 0) (ζ : ℝ) (Jv Jw : ℕ)
    (hJw : secondHWindowScale Jw ≤ 2 * g.Wcap)
    (hVs : ∀ α β : ZMod F, typeISecondNativeModuli d R H F α β ⊆ typeISecondInitialPNats (secondHWindowEnd Jv))
    (hWs : ∀ α β : ZMod F, typeISecondNativeFrequencies A R H F α β ⊆
      DIPoisson.finiteFrequencies (secondHWindowEnd Jw)) :
    ((min F H.card : ℕ) : ℝ) / F * cutoffClassSource f d R₀ H₀ ζ R H F A g.D g.C u ≤
      nativeGramCost g R₀ H₀ Jv Jw := by
  let w : ℝ := ((min F H.card : ℕ) : ℝ) / F
  have hw : 0 ≤ w := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hd0 := zero_lt_one.trans_le hD
  have hdec := cutoffClassSource_decomposition_le f d hd R₀ H₀ ζ R H
    (fun r hr => (hrow r hr).1) F A hd0 g.C u Jv Jw hVs hWs
  have hweighted := mul_le_mul_of_nonneg_left hdec hw
  have hz := classZeroSource_weighted_rh_M0 hx hD hC f hf d hd R H F R₀ H₀ hR hH
    hrow hHpos hprod A hA ζ u (typeISecondInitialPNats (secondHWindowEnd Jv))
  have hshell (s : ℕ × Bool × ℕ) (hs : s ∈ nativeShells d R Jv Jw) :
      w * classSignedSource f d R₀ H₀ ζ R H F A g.D g.C u s ≤
        Real.sqrt (nativeOffDiagonalSquare g R₀ H₀) := by
    exact Real.le_sqrt_of_sq_le (nativeSignedClass_uniform_sq_M0 hx h hm g hWcap u hu f hf d hd R H F
      R₀ H₀ hR hH hFR hH₀ hFH hRphys A hA ζ Jv Jw s hs hJw hscale)
  have hsum := sum_le_sum (s := nativeShells d R Jv Jw) hshell
  simp only [sum_const, nsmul_eq_mul] at hsum
  have hsum' : w * (∑ s ∈ nativeShells d R Jv Jw,
      classSignedSource f d R₀ H₀ ζ R H F A g.D g.C u s) ≤
      (2 * (Jv + 1 : ℕ) * (Jw + 1 : ℕ)) * Real.sqrt (nativeOffDiagonalSquare g R₀ H₀) := by
    rw [mul_sum]
    exact hsum.trans (mul_le_mul_of_nonneg_right (nativeShells_card d R Jv Jw) (Real.sqrt_nonneg _))
  apply hweighted.trans
  simpa only [mul_add, nativeGramCost] using add_le_add hz hsum'

end

end Erdos287.ClassicalDI.TypeI.Gram
