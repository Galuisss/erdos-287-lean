import Erdos287.ClassicalDI.TypeI.Plain
import Erdos287.ClassicalDI.FirstPoisson.Completion

namespace Erdos287.ClassicalDI.TypeI

noncomputable section

open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def firstLabelModulus {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (short aux r : ℕ) : ℕ :=
  A.primeSlopes (e (.inl 0)) * (modulus A * aux * (r * short))

def actualFirstLabelFunctional {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (short aux r : ℕ)
    (G : (q : ℕ) → [NeZero q] → ℕ → ℂ) : ℂ := by
  classical
  exact if h : Dispersion.poissonLabelGood A e N short aux r then
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    let q := firstLabelModulus A e short aux r
    letI : NeZero q := ⟨(canonical_prime_modulus_pos A preCutoff e
      (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    ∑ a ∈ retainedAuxiliaryRoots A e aux,
      retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux r h.2.1 a *
        G q (canonicalPrimeResidue A preCutoff e aux (r * short) a h.2.1 h.2.2.2.2.1)
  else 0

def actualFirstCutoffLabelError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (short aux r : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ :=
  actualFirstLabelFunctional A e N hN f short aux r
    (fun q _ c => unitSingleCutoffCount M q c V β - unitSingleRootFrequency M q c V β 0)

def actualFirstNonzeroLabel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (short aux r : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ :=
  actualFirstLabelFunctional A e N hN f short aux r
    (fun q _ c => ∑' h : ℤ, FirstPoisson.nonzeroFrequency M q c V β h)

def actualFirstFiniteLabel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (short aux r : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℂ)
    (H : ℕ) : ℂ :=
  actualFirstLabelFunctional A e N hN f short aux r
    (fun q _ c => ∑ h ∈ DIPoisson.finiteFrequencies H, FirstPoisson.nonzeroFrequency M q c V β h)

theorem actualFirstCutoffLabelError_poisson {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (short aux r : ℕ) {M : ℝ} (hM : 0 < M)
    (V : Finset ℕ) (β : ℕ → ℂ) :
    actualFirstCutoffLabelError A e N hN f short aux r M V β =
      actualFirstNonzeroLabel A e N hN f short aux r M V β := by
  classical
  unfold actualFirstCutoffLabelError actualFirstNonzeroLabel actualFirstLabelFunctional
  split_ifs with h
  · letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (firstLabelModulus A e short aux r) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e
        (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus preCutoff A.modulus * aux * (r * short))) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e
        (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    apply sum_congr rfl
    intro a ha
    congr 1
    exact FirstPoisson.unitSingleCutoffCount_sub_zero hM _ _
      (canonicalPrimeResidue_coprime A preCutoff e aux (r * short) a
        h.2.1 h.2.2.2.2.1 h.2.2.2.2.2 ha) V β
  · rfl

theorem actualFirstCutoffLabelError_very_low_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (short aux r : ℕ) (hr : 0 < r) (hrN : (r : ℝ) ≤ N ^ (3 : ℕ))
    {M : ℝ} (hM : 0 < M) (V : Finset ℕ) (β : ℕ → ℂ)
    (hheight : (firstLabelModulus A e short aux r : ℝ) / M ≤ N ^ (-(1 / 100 : ℝ))) :
    ‖actualFirstCutoffLabelError A e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f short aux r M V β‖ ≤
      M * N ^ (2 / (10 : ℝ) ^ 18) * (∑ v ∈ V, ‖β v‖) * N ^ (-9 : ℝ) := by
  classical
  have hN0 := Threshold.pos_of_quarter_le hN
  rw [actualFirstCutoffLabelError_poisson A e N _ f short aux r hM V β]
  unfold actualFirstNonzeroLabel actualFirstLabelFunctional
  split_ifs with h
  · letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (firstLabelModulus A e short aux r) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e
        (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    apply (FirstPoisson.firstRootFamily_very_low_height (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A preCutoff e
        (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)))
        f aux r h.2.1) hM hN (firstLabelModulus A e short aux r)
      (fun a => canonicalPrimeResidue A preCutoff e aux (r * short) a h.2.1 h.2.2.2.2.1)
      V β hheight).trans
    have hm := Dispersion.retainedRootWFWeight_l1_bound A preCutoff e hN f hf
      aux r h.1 h.2.1 h.2.2.1 hr hrN
    gcongr
  · simp only [norm_zero]
    positivity

theorem actualFirstCutoffLabelError_truncation_very_low_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (short aux r : ℕ) (hr : 0 < r) (hrN : (r : ℝ) ≤ N ^ (3 : ℕ))
    {M : ℝ} (hM : 0 < M) (V : Finset ℕ) (β : ℕ → ℂ)
    (hheight : (firstLabelModulus A e short aux r : ℝ) / M ≤ N ^ (-(1 / 100 : ℝ)))
    (H : ℕ) (hH : 0 < H) :
    ‖actualFirstCutoffLabelError A e N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f short aux r M V β -
      actualFirstFiniteLabel A e N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f short aux r M V β H‖ ≤
      M * N ^ (2 / (10 : ℝ) ^ 18) * (∑ v ∈ V, ‖β v‖) * (N ^ (-9 : ℝ) / H) := by
  classical
  have hN0 := Threshold.pos_of_quarter_le hN
  rw [actualFirstCutoffLabelError_poisson A e N _ f short aux r hM V β]
  unfold actualFirstNonzeroLabel actualFirstFiniteLabel actualFirstLabelFunctional
  split_ifs with h
  · letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (firstLabelModulus A e short aux r) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e
        (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    apply (FirstPoisson.firstRootFamily_truncation_very_low_height (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A preCutoff e
        (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)))
        f aux r h.2.1) hM hN (firstLabelModulus A e short aux r)
      (fun a => canonicalPrimeResidue A preCutoff e aux (r * short) a h.2.1 h.2.2.2.2.1)
      V β hheight H hH).trans
    have hm := Dispersion.retainedRootWFWeight_l1_bound A preCutoff e hN f hf
      aux r h.1 h.2.1 h.2.2.1 hr hrN
    gcongr
  · simp only [sub_self, norm_zero]
    positivity

end
end Erdos287.ClassicalDI.TypeI
