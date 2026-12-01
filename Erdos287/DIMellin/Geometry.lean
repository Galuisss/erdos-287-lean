import Erdos287.DIMellin.Columns
import Erdos287.DIAverage.SameSignCoprime
import Erdos287.DIAverage.CoprimeOpposite

/-! The actual complete coprime mixed geometry at every pair of Mellin frequencies. -/

namespace Erdos287.DIMellin

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage DoubleHeight
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

lemma natCarrier_positive (J : Finset ℕ) (hn : ∀ n ∈ J, 0 < n) :
    ∀ n ∈ natCarrier J, 0 < n := by
  intro n hnJ
  rcases Finset.mem_image.mp hnJ with ⟨m, hm, rfl⟩
  change (0 : ℤ) < m
  exact_mod_cast hn m hm

def sameSignIntegrand {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D τ P P₀ Q Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (ξ : ℂ) : ℂ :=
  sameSignSubfamilyGeometry hU hV (coprimeDyadicPairs U V) D
    (frequencyWindow P) (frequencyWindow Q) (hColumnNat P ξ) (bColumnNat Q B ξ)
    (fun _ hn => frequencyWindow_pos hn) (fun _ hn => frequencyWindow_pos hn)
    (fun _ => nativeSource false τ P P₀ Y hY ξ) (zero_lt_one.trans_le (source_window_one hY))

def oppositeIntegrand {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D τ P P₀ Q Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (ξ : ℂ) : ℂ :=
  ∑ q : coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
    subfamilyOppositeRawGeometry hU hV (coprimeDyadicPairs U V)
      (negativeFrequencyWindow P) (natCarrier (frequencyWindow Q)) (hColumnInt P ξ)
      (fun q => natCoefficient (bColumnNat Q B ξ q))
      (fun _ hn => negativeFrequencyWindow_neg hn)
      (natCarrier_positive _ (fun _ hn => frequencyWindow_pos hn))
      (fun _ => nativeSource true τ P P₀ Y hY ξ) (zero_lt_one.trans_le (source_window_one hY)) q

lemma continuous_mixedSourceGeometry {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (negative : Bool) (τ P P₀ Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y) :
    Continuous (fun ξ : ℂ => mixedPhysicalGeometricSum hu hv hn hm
      (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le (source_window_one hY)))
        (nativeSource negative τ P P₀ Y hY ξ).physical) := by
  unfold mixedPhysicalGeometricSum
  apply continuous_finset_sum
  intro q hq
  exact continuous_const.mul ((continuous_nativeSource_physical negative τ P P₀ Y hY
    (mixedPhysicalArgument n m q)).const_smul (1 / mixedRealModulus q : ℝ))

lemma continuous_sameSignColumns {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (I J : Finset ℕ) (a b : ℂ → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (ha : ∀ m, Continuous (fun ξ => a ξ m)) (hb : ∀ n, Continuous (fun ξ => b ξ n))
    (negative : Bool) (τ P P₀ Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y) :
    Continuous (fun ξ : ℂ => sameSignMixedGeometry hu hv I J (a ξ) (b ξ) hm hn
      (nativeSource negative τ P P₀ Y hY ξ) (zero_lt_one.trans_le (source_window_one hY))) := by
  unfold sameSignMixedGeometry
  apply continuous_finset_sum
  intro m hmI
  apply continuous_finset_sum
  intro n hnJ
  exact ((ha m).star.mul (hb n)).mul (continuous_mixedSourceGeometry hu hv
    (by exact_mod_cast (hn n n.property).ne') (by exact_mod_cast (hm m m.property).ne') negative τ P P₀ Y hY)

lemma continuous_oppositeColumns {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (I J : Finset ℤ) (a b : ℂ → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (ha : ∀ m, Continuous (fun ξ => a ξ m)) (hb : ∀ n, Continuous (fun ξ => b ξ n))
    (negative : Bool) (τ P P₀ Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y) :
    Continuous (fun ξ : ℂ => mixedOppositeRawGeometry hu hv I J (a ξ) (b ξ) hm hn
      (nativeSource negative τ P P₀ Y hY ξ) (zero_lt_one.trans_le (source_window_one hY))) := by
  unfold mixedOppositeRawGeometry
  apply continuous_finset_sum
  intro m hmI
  apply continuous_finset_sum
  intro n hnJ
  exact ((ha m).star.mul (hb n)).mul (continuous_mixedSourceGeometry hu hv
    (ne_of_gt (hn n n.property)) (ne_of_lt (hm m m.property)) negative τ P P₀ Y hY)

theorem continuous_sameSignIntegrand {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D τ P P₀ Q Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    Continuous (sameSignIntegrand hU hV D τ P P₀ Q Y hY B) := by
  unfold sameSignIntegrand sameSignSubfamilyGeometry
  apply continuous_finset_sum
  intro q hq
  apply continuous_const.mul
  unfold sameSignSubfamilyPhysicalTerm
  exact continuous_sameSignColumns _ _ _ _ _ _ _ _
    (fun n => (continuous_hColumnNat P n).star) (fun n => continuous_bColumnNat Q B q n) false τ P P₀ Y hY

theorem continuous_oppositeIntegrand {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D τ P P₀ Q Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    Continuous (oppositeIntegrand hU hV D τ P P₀ Q Y hY B) := by
  unfold oppositeIntegrand
  apply continuous_finset_sum
  intro q hq
  apply continuous_const.mul
  unfold subfamilyOppositeRawGeometry
  exact continuous_oppositeColumns _ _ _ _ _ _ _ _
    (fun n => (continuous_hColumnInt P n).star)
    (fun n => continuous_bColumnNat Q B q n.toNat) true τ P P₀ Y hY

end
end Erdos287.DIMellin
