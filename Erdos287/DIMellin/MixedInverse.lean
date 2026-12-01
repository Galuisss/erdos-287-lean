import Erdos287.DIMellin.SourceInverse

/-! Actual finite mixed-modulus sums commute with the complete source Mellin integral. -/

namespace Erdos287.DIMellin

noncomputable section

open MeasureTheory Set PairPrimeMoment MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage DoubleHeight
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def mixedSourceMellinTerm {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (negative : Bool) (τ P P₀ Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y) (U V : ℝ) (ξ : ℂ) : ℂ :=
  geometricMellinPhase ξ.im U * geometricMellinPhase (-ξ.im) V *
    mixedPhysicalGeometricSum hu hv hn hm
      (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le (source_window_one hY)))
      (nativeSource negative τ P P₀ Y hY ξ).physical

lemma mixedSourceMellinTerm_eq_sum {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (negative : Bool) (τ P P₀ Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y) (U V : ℝ) (ξ : ℂ) :
    mixedSourceMellinTerm hu hv hn hm negative τ P P₀ Y hY U V ξ =
      ∑ q ∈ mixedPhysicalModuli hu hv hn hm
        (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le (source_window_one hY))),
        (star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) : ℂ)) *
          sourceMellinTerm negative τ P P₀ Y hY U V (mixedPhysicalArgument n m q) ξ := by
  unfold mixedSourceMellinTerm mixedPhysicalGeometricSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  simp only [Complex.real_smul, sourceMellinTerm]
  ring

theorem mixedSourceMellinTerm_integrable {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (negative : Bool) (τ P P₀ Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y) (U V : ℝ) :
    Integrable (mixedSourceMellinTerm hu hv hn hm negative τ P P₀ Y hY U V) := by
  have hh := integrable_finsetSum
    (mixedPhysicalModuli hu hv hn hm (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le (source_window_one hY))))
    (fun q _ => (sourceMellinTerm_integrable negative τ P P₀ Y hY U V (mixedPhysicalArgument_pos hu hn hm q)).const_mul
      (star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) : ℂ)))
  exact hh.congr (Filter.Eventually.of_forall fun ξ => (mixedSourceMellinTerm_eq_sum hu hv hn hm negative τ P P₀ Y hY U V ξ).symm)

theorem mixedSourceMellinTerm_integral {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (negative : Bool) (τ P P₀ Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y) (U V : ℝ) :
    (∫ ξ : ℂ, mixedSourceMellinTerm hu hv hn hm negative τ P P₀ Y hY U V ξ) =
      mixedPhysicalGeometricSum hu hv hn hm
        (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le (source_window_one hY)))
        (inverseSourceKernel negative τ P P₀ Y hY U V) := by
  calc
    _ = ∫ ξ : ℂ, ∑ q ∈ mixedPhysicalModuli hu hv hn hm
        (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le (source_window_one hY))),
        (star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) : ℂ)) *
          sourceMellinTerm negative τ P P₀ Y hY U V (mixedPhysicalArgument n m q) ξ :=
      integral_congr_ae (Filter.Eventually.of_forall (mixedSourceMellinTerm_eq_sum hu hv hn hm negative τ P P₀ Y hY U V))
    _ = _ := by
      rw [integral_finsetSum _ (fun q _ =>
        (sourceMellinTerm_integrable negative τ P P₀ Y hY U V (mixedPhysicalArgument_pos hu hn hm q)).const_mul
          (star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) : ℂ)))]
      unfold mixedPhysicalGeometricSum
      apply Finset.sum_congr rfl
      intro q hq
      rw [integral_const_mul, sourceMellinTerm_integral negative τ P P₀ Y hY U V (mixedPhysicalArgument_pos hu hn hm q)]
      simp only [Complex.real_smul]
      ring

end
end Erdos287.DIMellin
