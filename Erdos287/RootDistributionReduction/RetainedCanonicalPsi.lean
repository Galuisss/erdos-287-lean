import Erdos287.RootDistributionReduction.CanonicalCoefficients
import Erdos287.RootDistributionReduction.RetainedHB

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset

theorem finite_ite_instance_irrel {α : Type*} (P : Prop) (d₁ d₂ : Decidable P) (x y : α) :
    @ite α P d₁ x y = @ite α P d₂ x y := by
  rw [Subsingleton.elim d₁ d₂]

theorem finite_pair_predicate_window_exchange {α β γ : Type*} (S : Finset α) (T : Finset β) (M : Finset γ)
    (a : α → ℝ) (b : β → ℝ) (w : γ → ℝ) (P : α → β → Prop) (Q : α → β → γ → Prop)
    [∀ d f, Decidable (P d f)] [∀ d f m, Decidable (Q d f m)] :
    (∑ d ∈ S, ∑ f ∈ T, a d * b f * (if P d f then ∑ m ∈ M, if Q d f m then w m else 0 else 0)) =
      ∑ m ∈ M, w m * ∑ d ∈ S, ∑ f ∈ T, if P d f ∧ Q d f m then a d * b f else 0 := by
  classical
  have hpoint (d : α) (f : β) :
      (if P d f then ∑ m ∈ M, if Q d f m then w m else 0 else 0) =
        ∑ m ∈ M, if P d f ∧ Q d f m then w m else 0 := by
    by_cases hP : P d f <;> simp only [hP, true_and, false_and, ite_true, ite_false, sum_const_zero]
  simp_rw [hpoint, mul_sum]
  rw [sum_rotate_three]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro f hf
  split_ifs <;> ring

def retainedLabelMangoldtWindow {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (q aux L R : ℕ) : ℝ :=
  ∑ m ∈ Ioc L R, ArithmeticFunction.vonMangoldt m * retainedCRTLabelCoefficient A U e lam q m aux

theorem retainedPairMangoldtWindow_eq_labels {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (q L R : ℕ) :
    (∑ d ∈ lam.support, ∑ f ∈ lam.support, lam d * lam f *
      (if rootCRTCompatible A U (e (.inl 1)) (extendDivisor e d) (extendDivisor e f) q then
        ∑ m ∈ Ioc L R, if m ≡ A.primeForm (e (.inl 0)) (rootCRTResidue A U (e (.inl 1))
          (extendDivisor e d) (extendDivisor e f) q)
          [MOD primeModulus A U (e (.inl 0)) (addSiftingDivisor (extendDivisor e d) (e (.inl 1)) q) (extendDivisor e f)] then
          ArithmeticFunction.vonMangoldt m else 0 else 0)) =
      ∑ aux ∈ retainedLabelCarrier lam.support, retainedLabelMangoldtWindow A U e lam q aux L R := by
  classical
  have hsum (m : ℕ) : (∑ aux ∈ retainedLabelCarrier lam.support, retainedCRTLabelCoefficient A U e lam q m aux) =
      ∑ d ∈ lam.support, ∑ f ∈ lam.support, if retainedCRTCondition A U e q m (d, f) then lam d * lam f else 0 := by
    simpa only [mul_one] using retainedCRTLabelCoefficient_sum A U e lam q m (fun _ ↦ 1)
  rw [finite_pair_predicate_window_exchange]
  unfold retainedLabelMangoldtWindow
  rw [sum_comm]
  simp only [← mul_sum, hsum]
  simp only [retainedCRTCondition]
  apply sum_congr rfl
  intro m hm
  apply congrArg (fun z : ℝ ↦ (ArithmeticFunction.vonMangoldt m : ℝ) * z)
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro f hf
  exact finite_ite_instance_irrel _ _ _ _ _

theorem retainedDivisorPrefix_eq_label_windows {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (q L t : ℕ) :
    (∑ d ∈ lam.support, ∑ f ∈ lam.support, (lam d : ℂ) * (lam f : ℂ) *
      divisorRootPrimePrefix A U (e (.inl 0)) (e (.inl 1)) L q (extendDivisor e d) (extendDivisor e f) t) =
      ((∑ aux ∈ retainedLabelCarrier lam.support,
        retainedLabelMangoldtWindow A U e lam q aux (A.primeForm (e (.inl 0)) L) t : ℝ) : ℂ) := by
  classical
  rw [← retainedPairMangoldtWindow_eq_labels A U e lam q (A.primeForm (e (.inl 0)) L) t]
  simp only [complex_finset_sum, Complex.ofReal_mul, apply_ite, Complex.ofReal_zero]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro f hf
  unfold divisorRootPrimePrefix vonMangoldtProgressionPrefix
  by_cases hc : rootCRTCompatible A U (e (.inl 1)) (extendDivisor e d) (extendDivisor e f) q
  · rw [ite_eq_left hc, ite_eq_left hc]
  · simp only [hc, ite_false, mul_zero]

/-- The grouped retained divisor coefficient gives exactly the canonical
prime-variable Mangoldt class, on its full literal Ioc window. -/
theorem retainedLabelMangoldtWindow_canonical {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (q aux L R : ℕ) [NeZero q]
    (haux : aux.Coprime (preSieveModulus U A.modulus)) (haux0 : 0 < aux)
    (hmain : q.Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime q) :
    retainedLabelMangoldtWindow A U e lam q aux L R =
      ∑ a ∈ retainedAuxiliaryRoots A e aux, retainedRootCoefficient A U e lam aux a haux *
        ∑ m ∈ Ioc L R, if (canonicalPrimeResidue A U e aux q a haux hmain :
          ZMod (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * q))) = m
          then ArithmeticFunction.vonMangoldt m else 0 := by
  classical
  let Q := A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * q)
  have hpoint (m : ℕ) (hm : m ∈ Ioc L R) := retainedCRTLabelCoefficient_canonical A U e lam aux q m
    (show 1 ≤ m from Nat.zero_le L |>.trans_lt (mem_Ioc.mp hm).1) haux haux0 hmain hslope
  unfold retainedLabelMangoldtWindow
  calc
    _ = ∑ m ∈ Ioc L R, ArithmeticFunction.vonMangoldt m *
        ∑ a ∈ retainedAuxiliaryRoots A e aux,
          if m ≡ canonicalPrimeResidue A U e aux q a haux hmain [MOD Q] then retainedRootCoefficient A U e lam aux a haux else 0 :=
      sum_congr rfl (fun m hm ↦ congrArg (fun z ↦ (ArithmeticFunction.vonMangoldt m : ℝ) * z) (hpoint m hm))
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro m hm
      have hclass : (canonicalPrimeResidue A U e aux q a haux hmain : ZMod Q) = (m : ZMod Q) ↔
          m ≡ canonicalPrimeResidue A U e aux q a haux hmain [MOD Q] := by
        rw [ZMod.natCast_eq_natCast_iff]
        exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
      by_cases hh : m ≡ canonicalPrimeResidue A U e aux q a haux hmain [MOD Q]
      · rw [ite_eq_left hh, ite_eq_left (hclass.mpr hh)]
        ring
      · rw [ite_eq_right hh, ite_eq_right (fun hc ↦ hh (hclass.mp hc))]
        ring

end

end Erdos287.PairPrimeMoment
