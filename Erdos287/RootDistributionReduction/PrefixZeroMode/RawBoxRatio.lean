import Erdos287.RatioAverage.BoxCoefficient
import Erdos287.RootDistributionReduction.PrefixZeroMode.RawFactorIntervals

namespace Erdos287.RatioAverage

noncomputable section

open scoped Classical

theorem isRough_zero_one (n : ℕ) : RoughMoebius.isRough 0 1 n := by
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  exact ⟨by exact_mod_cast hprime.pos, hprime.not_dvd_one⟩

theorem roughFactor_zero (kind : RoughFactors.Kind) (n : ℕ) :
    roughFactor kind 0 n = RoughFactors.factor kind n := by
  simp only [roughFactor, isRough_zero_one, ite_true]

/-- The actual finite convolution in one multiplicative box satisfies B3 uniformly in the extra modulus. -/
theorem RoughBox.raw_characterSum_b3 {k : ℕ} (B : RoughBox k) (hk : k ≤ 7)
    {v V T : ℝ} (hv : 1000000000000000000000000 ≤ v)
    (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (hT : 1 ≤ T) (t : Fin k → ℝ) (ht : ∀ i, 1 ≤ t i) (hmax : ∀ i, t i ≤ T)
    (hL0 : T ≤ (B.frontLower : ℝ)) (hU0 : (B.frontUpper : ℝ) ≤ 2 * T)
    (hL : ∀ i, t i ≤ B.tailLower i) (hU : ∀ i, (B.tailUpper i : ℝ) ≤ 2 * t i)
    (hprod : T * ∏ i, t i ≤ 2 * V) (hbox : V ≤ (2 : ℝ) ^ (k + 1) * T * ∏ i, t i)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hq : q ≤ ⌊Real.exp (Real.sqrt v)⌋₊) (d : ℕ) (hd : 1 ≤ d) (A Z N : ℕ) :
    ‖characterSum (Finset.Icc 1 N)
      (fun n => if Nat.Coprime n d then B.coefficient 0 A Z n else 0) χ‖ ≤
        (1000000000000000 * V * (2 + v) ^ 40 * b3Decay v) * (d.divisors.card : ℝ) ^ 2 := by
  have hv0 : 0 ≤ v := by linarith
  have hV0 : 0 ≤ V := (Real.exp_pos _).le.trans hVlower
  have hTpos : 0 < T := by linarith
  have hL1 : 1 ≤ 2 + v := by linarith
  have hprod1 : 1 ≤ ∏ i, t i := Finset.one_le_prod₀ (fun i _ => ht i)
  have hTV : T ≤ 2 * V := (le_mul_of_one_le_right hTpos.le hprod1).trans hprod
  have htwoT : 2 * T ≤ Real.exp v := (by linarith : 2 * T ≤ 4 * V).trans
    (four_mul_support_le_exp (by linarith) hVupper)
  have hupper : Real.log (2 * T) ≤ v := by
    have hh := Real.log_le_log (by positivity : 0 < 2 * T) htwoT
    simpa only [Real.log_exp] using hh
  have hlog := longest_length_log_lower hv hTpos hVlower
    (longest_length_power_bound hk hT t (fun i => by linarith [ht i]) hmax hbox)
  have hparameters := longest_factor_analytic_parameters hv hTpos hlog
  have hqreal : (q : ℝ) ≤ T ^ (1 / 2000000 : ℝ) :=
    ((Nat.cast_le.mpr hq).trans (Nat.floor_le (Real.exp_pos _).le)).trans hparameters.2.1
  let K := 20000000000 * T * (2 + v) ^ 21 * b3Decay v * (d.divisors.card : ℝ) ^ 2
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by positivity) (b3Decay_nonneg v)) (by positivity)
  have hinterval : ∀ l u : ℕ, B.frontLower ≤ l → l ≤ u → u ≤ B.frontUpper →
      ‖∑ n ∈ Finset.Icc l u,
        (if Nat.Coprime n d then roughFactor B.frontKind 0 n else 0) * χ (n : ZMod q)‖ ≤ K := by
    intro l u hLl hlu huU
    have hTl : T ≤ (l : ℝ) := hL0.trans (Nat.cast_le.mpr hLl)
    have huT : (u : ℝ) ≤ 2 * T := (Nat.cast_le.mpr huU).trans hU0
    have hh := Erdos287.PairPrimeMoment.raw_factor_interval_coprime_bound χ hχ B.frontKind
      hparameters.1 hqreal hlu hTl huT hparameters.2.2 hd
    apply (show ‖∑ n ∈ Finset.Icc l u,
      (if Nat.Coprime n d then roughFactor B.frontKind 0 n else 0) * χ (n : ZMod q)‖ ≤
      10 * (1 + Real.log (2 * T)) * RoughFactors.envelope T (Real.exp (v ^ (1 / 4 : ℝ))) d from by
        simpa only [roughFactor_zero] using hh).trans
    exact rough_envelope_longest_budget d hv hTpos hlog hupper
  have hconv := norm_intervalConvolution_characterSum_le
    (dyadicTailBox B.tailLower B.tailUpper) (fun x => ∏ i, x i)
    (fun x => ∏ i, roughFactor (B.tailKind i) 0 (x i))
    (roughFactor B.frontKind 0)
    B.frontLower B.frontUpper A Z N d χ hK hinterval
  have htail := B.tail_l1 (w := 0) hk hv hV0 hVupper hT t ht hmax hL hU hprod
  calc
    _ ≤ (∑ x ∈ dyadicTailBox B.tailLower B.tailUpper,
        ‖∏ i, roughFactor (B.tailKind i) 0 (x i)‖) * K := hconv
    _ ≤ (256 * V / T * (2 + v) ^ 7) * K := mul_le_mul_of_nonneg_right htail hK
    _ = 5120000000000 * V * (2 + v) ^ 28 * b3Decay v * (d.divisors.card : ℝ) ^ 2 := by
      dsimp [K]
      generalize (2 + v) = L
      field_simp [hTpos.ne']
      ring
    _ ≤ _ := by
      have hp : (2 + v) ^ 28 ≤ (2 + v) ^ 40 := pow_le_pow_right₀ hL1 (by norm_num)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (b3Decay_nonneg v)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num : (5120000000000 : ℝ) ≤ 1000000000000000) hV0)
        hp (by positivity) (by positivity)


/-- B2 with the concrete rough convolution, original unit restrictions and actual class maximum. -/
theorem RoughBox.raw_ratioMean_bound {k : ℕ} (B : RoughBox k) (hk : k ≤ 7)
    (a : ℕ → ℂ) {v V T : ℝ} (hv : 1000000000000000000000000 ≤ v)
    (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (hT : 1 ≤ T) (t : Fin k → ℝ) (ht : ∀ i, 1 ≤ t i) (hmax : ∀ i, t i ≤ T)
    (hL0 : T ≤ (B.frontLower : ℝ)) (hU0 : (B.frontUpper : ℝ) ≤ 2 * T)
    (hL : ∀ i, t i ≤ B.tailLower i) (hU : ∀ i, (B.tailUpper i : ℝ) ≤ 2 * t i)
    (hprod : T * ∏ i, t i ≤ 2 * V) (hbox : V ≤ (2 : ℝ) ^ (k + 1) * T * ∏ i, t i)
    (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (ha : ∀ n ∈ Finset.Icc 1 ⌊2 * V⌋₊, ‖a n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (A Z : ℕ) :
    ratioMean a (B.coefficient 0 A Z) ⌊2 * V⌋₊ H ≤
      V ^ 2 * Real.exp (-Real.sqrt v / 2) := by
  have hv0 : 0 ≤ v := by linarith
  have hV1 : 1 ≤ V := (Real.one_le_exp (by linarith : 0 ≤ v / 15)).trans hVlower
  have hTpos : 0 < T := by linarith
  have hprod1 : 1 ≤ ∏ i, t i := Finset.one_le_prod₀ (fun i _ => ht i)
  have hTV : T ≤ 2 * V := (le_mul_of_one_le_right hTpos.le hprod1).trans hprod
  have htwoT : 2 * T ≤ Real.exp v := (by linarith : 2 * T ≤ 4 * V).trans
    (four_mul_support_le_exp (by linarith) hVupper)
  have hfront1 : 1 ≤ B.frontLower := by exact_mod_cast hT.trans hL0
  have htail1 (i : Fin k) : 1 ≤ B.tailLower i := by exact_mod_cast (ht i).trans (hL i)
  have hfrontlog : Real.log B.frontUpper ≤ v := by
    by_cases hzero : B.frontUpper = 0
    · simpa only [hzero, Nat.cast_zero, Real.log_zero] using hv0
    · have hh := Real.log_le_log (show (0 : ℝ) < B.frontUpper by exact_mod_cast (show 0 < B.frontUpper by omega))
        (hU0.trans htwoT)
      simpa only [Real.log_exp] using hh
  have htaillog (i : Fin k) : Real.log (B.tailUpper i) ≤ v := by
    by_cases hzero : B.tailUpper i = 0
    · simpa only [hzero, Nat.cast_zero, Real.log_zero] using hv0
    · have hh := Real.log_le_log (show (0 : ℝ) < B.tailUpper i by exact_mod_cast (show 0 < B.tailUpper i by omega))
        ((hU i).trans ((mul_le_mul_of_nonneg_left (hmax i) (by norm_num)).trans htwoT))
      simpa only [Real.log_exp] using hh
  apply ratioMean_bound_of_b3 a (B.coefficient 0 A Z)
    hv hV1 hVupper H hH ha
  · intro n hn
    exact B.norm_coefficient_le hk hv0 hfront1 htail1 hfrontlog htaillog A Z n
      (by have := (Finset.mem_Icc.mp hn).1; omega)
  · intro r _hr hr χ hχ d hd
    exact B.raw_characterSum_b3 hk hv hVlower hVupper hT t ht hmax hL0 hU0 hL hU hprod hbox
      χ hχ hr d hd A Z ⌊2 * V⌋₊


end

end Erdos287.RatioAverage
