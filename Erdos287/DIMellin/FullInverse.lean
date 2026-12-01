import Erdos287.DIMellin.MixedInverse
import Erdos287.DIMellin.FiniteIntegral

/-! Exact full-frequency inversion on the original finite coprime mixed geometry. -/

namespace Erdos287.DIMellin

noncomputable section

open MeasureTheory Set PairPrimeMoment MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage DoubleHeight
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def sameSignColumnMellinTerm {U V : ℝ} (τ P P₀ Q Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    (q : coprimeDyadicPairs U V) (m : frequencyWindow P) (n : frequencyWindow Q) : ℂ → ℂ :=
  mixedSourceMellinTerm (n := (n : ℤ)) (m := (m : ℤ)) (coprimePair_left_pos q) (coprimePair_right_pos q)
    (by exact_mod_cast (frequencyWindow_pos n.property).ne') (by exact_mod_cast (frequencyWindow_pos m.property).ne')
    false τ P P₀ Y hY ((m : ℝ) / P) ((n : ℝ) / Q)

def sameSignColumnInverseTerm {U V : ℝ} (τ P P₀ Q Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    (q : coprimeDyadicPairs U V) (m : frequencyWindow P) (n : frequencyWindow Q) : ℂ :=
  mixedPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) (coprimePair_left_pos q) (coprimePair_right_pos q)
    (by exact_mod_cast (frequencyWindow_pos n.property).ne') (by exact_mod_cast (frequencyWindow_pos m.property).ne')
    (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le (source_window_one hY)))
    (inverseSourceKernel false τ P P₀ Y hY ((m : ℝ) / P) ((n : ℝ) / Q))

def sameSignInverseGeometry {U V : ℝ} (D τ P P₀ Q Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) : ℂ :=
  ∑ q : coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
    ∑ m : frequencyWindow P, ∑ n : frequencyWindow Q, B q n * sameSignColumnInverseTerm τ P P₀ Q Y hY q m n

lemma sameSignIntegrand_eq_expanded {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D τ P P₀ Q Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y) (B : coprimeDyadicPairs U V → ℕ → ℂ) (ξ : ℂ) :
    sameSignIntegrand hU hV D τ P P₀ Q Y hY B ξ =
      ∑ q : coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
        ∑ m : frequencyWindow P, ∑ n : frequencyWindow Q, B q n * sameSignColumnMellinTerm τ P P₀ Q Y hY q m n ξ := by
  unfold sameSignIntegrand sameSignSubfamilyGeometry
  apply Finset.sum_congr rfl
  intro q hq
  congr 1
  unfold sameSignSubfamilyPhysicalTerm sameSignMixedGeometry
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  simp only [sameSignColumnMellinTerm, mixedSourceMellinTerm, hColumnNat, bColumnNat,
    starRingEnd_apply, star_star]
  ring

theorem sameSign_integral_eq_inverse {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D τ P P₀ Q Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y) (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    Integrable (sameSignIntegrand hU hV D τ P P₀ Q Y hY B) ∧
      (∫ ξ : ℂ, sameSignIntegrand hU hV D τ P P₀ Q Y hY B ξ) = sameSignInverseGeometry D τ P P₀ Q Y hY B := by
  have hf (q : coprimeDyadicPairs U V) (m : frequencyWindow P) (n : frequencyWindow Q) :
      Integrable (sameSignColumnMellinTerm τ P P₀ Q Y hY q m n) :=
    mixedSourceMellinTerm_integrable _ _ _ _ _ _ _ _ _ _ _ _
  have hs := integrable_weighted_triple_sum
    (fun q : coprimeDyadicPairs U V => ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ))
    (fun q (_m : frequencyWindow P) (n : frequencyWindow Q) => B q n)
    (sameSignColumnMellinTerm τ P P₀ Q Y hY) hf
  refine ⟨hs.1.congr (Filter.Eventually.of_forall fun ξ => (sameSignIntegrand_eq_expanded hU hV D τ P P₀ Q Y hY B ξ).symm), ?_⟩
  calc
    _ = ∫ ξ : ℂ, ∑ q : coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
        ∑ m : frequencyWindow P, ∑ n : frequencyWindow Q, B q n * sameSignColumnMellinTerm τ P P₀ Q Y hY q m n ξ :=
      integral_congr_ae (Filter.Eventually.of_forall (sameSignIntegrand_eq_expanded hU hV D τ P P₀ Q Y hY B))
    _ = _ := by
      rw [hs.2]
      unfold sameSignColumnMellinTerm
      simp_rw [mixedSourceMellinTerm_integral]
      rfl

def oppositeColumnMellinTerm {U V : ℝ} (τ P P₀ Q Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    (q : coprimeDyadicPairs U V) (m : negativeFrequencyWindow P) (n : natCarrier (frequencyWindow Q)) : ℂ → ℂ :=
  mixedSourceMellinTerm (n := n) (m := m) (coprimePair_left_pos q) (coprimePair_right_pos q)
    (ne_of_gt (natCarrier_positive _ (fun _ hn => frequencyWindow_pos hn) n n.property))
    (ne_of_lt (negativeFrequencyWindow_neg m.property)) true τ P P₀ Y hY
    ((m.val.natAbs : ℝ) / P) ((n.val.toNat : ℝ) / Q)

def oppositeColumnInverseTerm {U V : ℝ} (τ P P₀ Q Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    (q : coprimeDyadicPairs U V) (m : negativeFrequencyWindow P) (n : natCarrier (frequencyWindow Q)) : ℂ :=
  mixedPhysicalGeometricSum (n := n) (m := m) (coprimePair_left_pos q) (coprimePair_right_pos q)
    (ne_of_gt (natCarrier_positive _ (fun _ hn => frequencyWindow_pos hn) n n.property))
    (ne_of_lt (negativeFrequencyWindow_neg m.property))
    (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le (source_window_one hY)))
    (inverseSourceKernel true τ P P₀ Y hY ((m.val.natAbs : ℝ) / P) ((n.val.toNat : ℝ) / Q))

def oppositeInverseGeometry {U V : ℝ} (D τ P P₀ Q Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) : ℂ :=
  ∑ q : coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
    ∑ m : negativeFrequencyWindow P, ∑ n : natCarrier (frequencyWindow Q),
      B q n.val.toNat * oppositeColumnInverseTerm τ P P₀ Q Y hY q m n

lemma oppositeIntegrand_eq_expanded {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D τ P P₀ Q Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y) (B : coprimeDyadicPairs U V → ℕ → ℂ) (ξ : ℂ) :
    oppositeIntegrand hU hV D τ P P₀ Q Y hY B ξ =
      ∑ q : coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
        ∑ m : negativeFrequencyWindow P, ∑ n : natCarrier (frequencyWindow Q),
          B q n.val.toNat * oppositeColumnMellinTerm τ P P₀ Q Y hY q m n ξ := by
  unfold oppositeIntegrand
  apply Finset.sum_congr rfl
  intro q hq
  congr 1
  unfold subfamilyOppositeRawGeometry mixedOppositeRawGeometry
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  simp only [oppositeColumnMellinTerm, mixedSourceMellinTerm, hColumnInt, bColumnNat, natCoefficient,
    starRingEnd_apply, star_star]
  ring

theorem opposite_integral_eq_inverse {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D τ P P₀ Q Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y) (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    Integrable (oppositeIntegrand hU hV D τ P P₀ Q Y hY B) ∧
      (∫ ξ : ℂ, oppositeIntegrand hU hV D τ P P₀ Q Y hY B ξ) = oppositeInverseGeometry D τ P P₀ Q Y hY B := by
  have hf (q : coprimeDyadicPairs U V) (m : negativeFrequencyWindow P) (n : natCarrier (frequencyWindow Q)) :
      Integrable (oppositeColumnMellinTerm τ P P₀ Q Y hY q m n) :=
    mixedSourceMellinTerm_integrable _ _ _ _ _ _ _ _ _ _ _ _
  have hs := integrable_weighted_triple_sum
    (fun q : coprimeDyadicPairs U V => ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ))
    (fun q (_m : negativeFrequencyWindow P) (n : natCarrier (frequencyWindow Q)) => B q n.val.toNat)
    (oppositeColumnMellinTerm τ P P₀ Q Y hY) hf
  refine ⟨hs.1.congr (Filter.Eventually.of_forall fun ξ => (oppositeIntegrand_eq_expanded hU hV D τ P P₀ Q Y hY B ξ).symm), ?_⟩
  calc
    _ = ∫ ξ : ℂ, ∑ q : coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
        ∑ m : negativeFrequencyWindow P, ∑ n : natCarrier (frequencyWindow Q),
          B q n.val.toNat * oppositeColumnMellinTerm τ P P₀ Q Y hY q m n ξ :=
      integral_congr_ae (Filter.Eventually.of_forall (oppositeIntegrand_eq_expanded hU hV D τ P P₀ Q Y hY B))
    _ = _ := by
      rw [hs.2]
      unfold oppositeColumnMellinTerm
      simp_rw [mixedSourceMellinTerm_integral]
      rfl

end
end Erdos287.DIMellin
