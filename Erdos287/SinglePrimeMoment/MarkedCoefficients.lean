import Erdos287.SinglePrimeMoment.MarkedIntegral

namespace Erdos287.SinglePrimeMoment

noncomputable section

open MeasureTheory BFMCoefficients ZeroMomentMellin

/-- Insert unit divisors at the marked coordinates of the actual original coefficient. -/
def extendDivisor {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) (d : Fin n → ℕ) : Fin k → ℕ :=
  fun i ↦ Sum.elim (fun _ ↦ 1) d (e.symm i)

@[simp] theorem extendDivisor_marked {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k)
    (d : Fin n → ℕ) (i : Fin m) : extendDivisor e d (e (.inl i)) = 1 := by simp [extendDivisor]

@[simp] theorem extendDivisor_retained {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k)
    (d : Fin n → ℕ) (i : Fin n) : extendDivisor e d (e (.inr i)) = d i := by simp [extendDivisor]

theorem extendDivisor_injective {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) :
    Function.Injective (extendDivisor e) := by
  intro d f h
  funext i
  simpa only [extendDivisor_retained] using congrFun h (e (.inr i))

theorem extendDivisor_prod {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) (d : Fin n → ℕ) :
    (∏ i : Fin k, extendDivisor e d i) = ∏ i : Fin n, d i := by
  rw [← e.prod_comp, Fintype.prod_sum_type]
  simp

def markedCoefficients {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) (lam : (Fin k → ℕ) →₀ ℝ) :
    (Fin n → ℕ) →₀ ℝ :=
  Finsupp.comapDomain (extendDivisor e) lam (extendDivisor_injective e).injOn

@[simp] theorem markedCoefficients_apply {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k)
    (lam : (Fin k → ℕ) →₀ ℝ) (d : Fin n → ℕ) : markedCoefficients e lam d = lam (extendDivisor e d) :=
  Finsupp.comapDomain_apply _ _ _ _

theorem markedCoefficients_mem_support {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k)
    (lam : (Fin k → ℕ) →₀ ℝ) (d : Fin n → ℕ) :
    d ∈ (markedCoefficients e lam).support ↔ extendDivisor e d ∈ lam.support := by
  simp only [Finsupp.mem_support_iff, markedCoefficients_apply]

theorem divisorMellinFactor_extend {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k)
    (N : ℝ) (d : Fin n → ℕ) (s : Fin k → ℝ) :
    divisorMellinFactor N (extendDivisor e d) s =
      divisorMellinFactor N d (fun j ↦ s (e (.inr j))) := by
  unfold divisorMellinFactor
  rw [← e.prod_comp, Fintype.prod_sum_type]
  simp only [extendDivisor_marked, extendDivisor_retained, ArithmeticFunction.moebius_apply_one,
    Int.cast_one, Nat.cast_one, Real.log_one, zero_div, mellinExponential, Complex.ofReal_zero, mul_zero, neg_zero,
    Complex.exp_zero, mul_one, Finset.prod_const_one, one_mul]

/-- The original coefficient density is retained after fixing any marked divisors to `1`. -/
def retainedPairMellinIntegrand {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) (h δ N : ℝ)
    (d f : Fin n → ℕ) (z : (Fin k → ℝ) × (Fin k → ℝ)) : ℂ :=
  kernelDensityPair k h δ z * divisorMellinFactor N d (fun j ↦ z.1 (e (.inr j))) *
    divisorMellinFactor N f (fun j ↦ z.2 (e (.inr j)))

theorem retainedPairMellinIntegrand_eq {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) (h δ N : ℝ)
    (d f : Fin n → ℕ) : retainedPairMellinIntegrand e h δ N d f =
      pairMellinIntegrand k h δ N (extendDivisor e d) (extendDivisor e f) := by
  funext z
  simp only [retainedPairMellinIntegrand, pairMellinIntegrand, coefficientMellinIntegrand,
    divisorMellinFactor_extend, kernelDensityPair]
  ring

theorem retainedPairMellinIntegrand_integrable {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k)
    {h : ℝ} (hh : 0 < h) (δ N : ℝ) (d f : Fin n → ℕ) :
    Integrable (retainedPairMellinIntegrand e h δ N d f) := by
  rw [retainedPairMellinIntegrand_eq]
  exact pairMellinIntegrand_integrable k hh δ N _ _

theorem markedCoefficients_pair_mellin_inverse {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k)
    {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N) (d f : Fin n → ℕ) :
    ((markedCoefficients e (coefficients k h δ N hh hN) d *
      markedCoefficients e (coefficients k h δ N hh hN) f : ℝ) : ℂ) =
        ∫ z, retainedPairMellinIntegrand e h δ N d f z := by
  rw [markedCoefficients_apply, markedCoefficients_apply, retainedPairMellinIntegrand_eq]
  simpa only [coefficients_apply] using coefficient_pair_mellin_inverse k hh δ N (extendDivisor e d) (extendDivisor e f)

attribute [local irreducible] sieveDimension

def sieveMarkedCoefficients {m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : 1 < N) : (Fin n → ℕ) →₀ ℝ := markedCoefficients e (sieveCoefficients N hN)

theorem sieveMarkedCoefficients_support {m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : 1 < N) {d : Fin n → ℕ} (hd : d ∈ (sieveMarkedCoefficients e N hN).support) :
    (∀ j, 0 < d j) ∧ ((∏ j, d j : ℕ) : ℝ) ≤ N ^ sieveDelta := by
  have hs := (markedCoefficients_mem_support e (sieveCoefficients N hN) d).mp hd
  obtain ⟨hpos, hprod⟩ := sieveCoefficients_support hN hs
  rw [extendDivisor_prod] at hprod
  exact ⟨fun j ↦ by simpa only [extendDivisor_retained] using hpos (e (.inr j)), hprod⟩

theorem abs_sieveMarkedCoefficients_le_one {m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : 1 < N) (d : Fin n → ℕ) : |sieveMarkedCoefficients e N hN d| ≤ 1 :=
  abs_sieveCoefficients_le_one N hN (extendDivisor e d)

end

end Erdos287.SinglePrimeMoment
