import Erdos287.FactorableUpper.SeparatedBox
import Erdos287.FactorableUpper.Threshold

/-! Uniform factorization and Fourier mass for each surviving dyadic box. -/

namespace Erdos287.FactorableUpper

noncomputable section

open Finset
open scoped Classical

attribute [local irreducible] sieveDimension M26

variable {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι] {j : ℕ}

theorem separatedBox_wellFactorable_M26 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hsmall : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) (z : ℕ)
    (p : Fin j → ℕ)
    (hps : List.ofFn p ∈ Chen.LinearSieve.rosserTerms P z true
      (N ^ (DispersionExponents.sieveLevel - 1 / (10 : ℝ) ^ 7)))
    (b : Fin j → ℕ) (hb : ∀ i, dyadicIndex (p i) = b i)
    (c : ι → Fin j → ZMod q) (m : ι → ZMod q) (J : ℕ) :
    DivisorWellFactorable j (N ^ (DispersionExponents.sieveLevel - 1 / (10 : ℝ) ^ 8))
      (boxWeight (separatedBoxFactors P hP b c m J)) := by
  have hbox : List.Forall₂ (fun (b : BoxFactor) (p : ℕ) => b.bound ≤ 2 * (p : ℝ))
      (separatedBoxFactors P hP b c m J) (List.ofFn p) := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [separatedBoxFactors], ?_⟩
    intro i hi₁ hi₂
    have hi : i < j := by simpa using hi₂
    have hpP : p ⟨i, hi⟩ ∈ P :=
      (Chen.LinearSieve.mem_rosserTerms_factors P z true _ hps _ (by simp)).1
    simpa only [separatedBoxFactors, List.get_eq_getElem, List.getElem_ofFn] using
      dyadicPrimeFactor_bound hP hpP (hb ⟨i, hi⟩)
        (fun n => separatedPhase c m ⟨i, hi⟩ (logCode J n))
        (fun n => (norm_separatedPhase c m ⟨i, hi⟩ _).le)
  have h := rosserBox_wellFactorable_M26 P hP hN hsmall z hps
    (separatedBoxFactors P hP b c m J) hbox
  simpa only [separatedBoxFactors_length] using h

theorem separatedBox_smallPrime_wellFactorable_M26 (S : BoundingSieve)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hsmall : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) (z : ℕ)
    (p : Fin j → ℕ)
    (hps : List.ofFn p ∈ Chen.LinearSieve.rosserTerms P z true
      (N ^ (DispersionExponents.sieveLevel - 1 / (10 : ℝ) ^ 7)))
    (b : Fin j → ℕ) (hb : ∀ i, dyadicIndex (p i) = b i)
    (c : ι → Fin j → ZMod q) (m : ι → ZMod q) (J : ℕ) :
    DivisorWellFactorable (j + 3) (N ^ DispersionExponents.sieveLevel)
      (boxWeight (separatedBoxFactors P hP b c m J) * smallPrimeCoefficient S N) :=
  smallPrimeConvolution_wellFactorable_M26 S hN _ _
    (separatedBox_wellFactorable_M26 P hP hN hsmall z p hps b hb c m J)

theorem DivisorWellFactorable.mono_order {a b : ℕ} (hab : a ≤ b) {D : ℝ}
    {w : ArithmeticFunction ℂ} (hw : DivisorWellFactorable a D w) :
    DivisorWellFactorable b D w := by
  intro X Y hX hY hXY
  obtain ⟨f, g, hwfg, hf, hg, hfn, hgn⟩ := hw X Y hX hY hXY
  refine ⟨f, g, hwfg, hf, hg, ?_, ?_⟩
  all_goals
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · have hτ : (1 : ℝ) ≤ n.divisors.card := by
        exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
      first | exact (hfn n).trans (pow_le_pow_right₀ hτ hab)
            | exact (hgn n).trans (pow_le_pow_right₀ hτ hab)

theorem zero_wellFactorable (j : ℕ) (D : ℝ) :
    DivisorWellFactorable j D (0 : ArithmeticFunction ℂ) := by
  intro X Y hX hY hXY
  refine ⟨0, 1, by simp, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact (hn rfl).elim
  · intro n hn
    have hn1 : n = 1 := by
      by_contra h
      exact hn (ArithmeticFunction.one_apply_ne h)
    simpa only [hn1, Nat.cast_one] using hY
  · intro n
    simp only [ArithmeticFunction.zero_apply, norm_zero]
    positivity
  · intro n
    by_cases hn : n = 1
    · simp [hn]
    · rw [ArithmeticFunction.one_apply_ne hn, norm_zero]
      positivity

theorem separated_box_family_l1_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    [NeZero (codeModulus N)] (A : ι → ℤ) (L : ι → ℕ)
    (hL : ∀ i, L i ≤ codeModulus N) (hι : Fintype.card ι ≤ 2 * j) :
    (∑ _b : Fin j → Fin (dyadicCount N), ∑ m : ι → ZMod (codeModulus N),
      ‖jointCoefficient A L m‖) ≤
      (2 * Real.log N) ^ j * (15 * Real.log N) ^ (2 * j) := by
  have hv := one_le_log_of_M26_quarter_le hN
  have hinner := (jointCoefficient_l1 A L hL).trans
    (pow_le_pow_left₀ (by positivity : 0 ≤ 3 + 2 * Real.log (codeModulus N : ℝ))
      (codeModulus_log_budget_M26 hN) (Fintype.card ι))
  have hpower := pow_le_pow_right₀ (show 1 ≤ 15 * Real.log N by linarith) hι
  have hsum0 : 0 ≤ ∑ m : ι → ZMod (codeModulus N), ‖jointCoefficient A L m‖ :=
    sum_nonneg (fun m _ => norm_nonneg _)
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (dyadicCount_budget_M26 hN) j)
    (hinner.trans hpower) hsum0 (by positivity)

end

end Erdos287.FactorableUpper
