import Erdos287.DIAverage.SameSignGeometry.Support
import Erdos287.DIBilinear.SameSignAggregate
import Erdos287.DIAverage.Subfamily.FiniteCauchy

/-! The actual all-even-weight mixed holomorphic family after the two modulus sums. -/

namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def sameSignHolomorphicTerm {U V Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (S : Finset (dyadicPairWindow U V))
    (w : ∀ q : S, CuspNormalizer.Data q.val.val.1 q.val.val.2)
    (I J : Finset ℕ) (a : ℕ → ℂ) (b : S → ℕ → ℂ)
    (g : S → LogTest Y) (q : S) : ℂ := by
  letI : NeZero (q.val.val.1 * q.val.val.2) := ⟨(dyadicPairLevel_pos hU hV q.val).ne'⟩
  exact mixedHolomorphicPairing (w q)
    (by have hh := dyadicPairWindow_left_gt_one hU hV.le q.val; omega) (g q) I J
    (fun n => conj (a n)) (b q)

def sameSignHolomorphicFamily {U V Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (S : Finset (dyadicPairWindow U V))
    (w : ∀ q : S, CuspNormalizer.Data q.val.val.1 q.val.val.2)
    (D : ℝ) (I J : Finset ℕ) (a : ℕ → ℂ) (b : S → ℕ → ℂ) (g : S → LogTest Y) : ℂ :=
  ∑ q : S, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
    sameSignHolomorphicTerm hU hV S w I J a b g q

theorem sameSignHolomorphicFamily_bound {U V P Q D Y d : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (S : Finset (dyadicPairWindow U V))
    (w : ∀ q : S, CuspNormalizer.Data q.val.val.1 q.val.val.2)
    (I J : Finset ℕ) (a : ℕ → ℂ) (b : S → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : S → LogTest Y) (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hmP : ∀ m ∈ I, (m : ℝ) ≤ 2 * P) (hnQ : ∀ n ∈ J, (n : ℝ) ≤ 2 * Q)
    (hA : (∑ n ∈ I, ‖a n‖ ^ 2) ≤ 2 * P) :
    ‖sameSignHolomorphicFamily hU hV S w D I J a b g‖ ≤
      1600 * d * D * U * Real.sqrt (V * P) * Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
        Real.sqrt (∑ q : S, ∑ n ∈ J, ‖b q n‖ ^ 2) := by
  have hU0 := zero_lt_one.trans hU
  have hpoint (q : S) :
      ‖sameSignHolomorphicTerm hU hV S w I J a b g q‖ ≤
        (400 * d) * Real.sqrt ((1 + P / (U * V)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
          Real.sqrt ((1 + Q / (U * V)) * ∑ n ∈ J, ‖b q n‖ ^ 2) := by
    letI : NeZero (q.val.val.1 * q.val.val.2) := ⟨(dyadicPairLevel_pos hU hV q.val).ne'⟩
    have hleft : 0 < q.val.val.1 := by have hh := dyadicPairWindow_left_gt_one hU hV.le q.val; omega
    have hh := mixedHolomorphicPairing_bound (w q) hleft (g q) I J (fun n => conj (a n)) (b q)
      hP hQ hm hn hmP hnQ
    simp only [Complex.norm_conj] at hh
    change ‖mixedHolomorphicPairing (w q) hleft (g q) I J (fun n => conj (a n)) (b q)‖ ≤ _
    apply hh.trans
    have hb := dyadicPairWindow_bounds hU0.le hV.le q.val
    have hlevel : U * V ≤ (q.val.val.1 * q.val.val.2 : ℕ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hb.1.1 hb.2.1 hV.le (hU0.trans_le hb.1.1).le
    have hp := div_le_div_of_nonneg_left hP.le (mul_pos hU0 hV) hlevel
    have hq := div_le_div_of_nonneg_left hQ.le (mul_pos hU0 hV) hlevel
    have hder := hg q
    gcongr
  have hh := norm_dyadic_subfamily_sum_le hU0 hV hD hP hQ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 400) hd) S
    (fun _q : S => ∑ n ∈ I, ‖a n‖ ^ 2)
    (fun q : S => ∑ n ∈ J, ‖b q n‖ ^ 2)
    (sameSignHolomorphicTerm hU hV S w I J a b g)
    (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (fun _ => hA) hpoint
  unfold sameSignHolomorphicFamily
  convert hh using 1 <;> ring

end
end Erdos287.DIAverage
