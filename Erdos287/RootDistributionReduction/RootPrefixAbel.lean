import Erdos287.RootDistributionReduction.PrimeVariableFactors

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

def finiteAbelTransform (X Y : ℕ) : (ℕ → ℂ) →ₗ[ℂ] ℂ where
  toFun F := F Y / (Real.log Y : ℂ) + ∑ t ∈ Finset.Ico X Y,
    F t * ((Real.log t : ℂ)⁻¹ - (Real.log ((t + 1 : ℕ) : ℝ) : ℂ)⁻¹)
  map_add' F G := by
    simp only [Pi.add_apply, add_div, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c F := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_div_assoc, mul_assoc,
      RingHom.id_apply]

def divisorRootPrimePrefix {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (L q : ℕ) (d f : Fin k → ℕ) (t : ℕ) : ℂ :=
  if rootCRTCompatible A U j d f q then
    vonMangoldtProgressionPrefix (A.primeForm i L) t
      (primeModulus A U i (addSiftingDivisor d j q) f)
      (A.primeForm i (rootCRTResidue A U j d f q)) else 0

theorem divisorRootAbel_eq_transform {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (L R q : ℕ) (d f : Fin k → ℕ) :
    divisorRootAbel A U i j L R q d f =
      finiteAbelTransform (A.primeForm i L) (A.primeForm i R) (divisorRootPrimePrefix A U i j L q d f) := by
  classical
  by_cases hc : rootCRTCompatible A U j d f q <;>
    simp only [divisorRootAbel, divisorRootPrimePrefix, finiteAbelTransform, LinearMap.coe_mk,
      AddHom.coe_mk, hc, ite_true, ite_false, zero_div, zero_mul, Finset.sum_const_zero, add_zero]

attribute [local irreducible] sieveDimension M26

/-- The true signed Λ root error with all original λ, σ and Rosser coefficients
held fixed, and the prime-variable upper endpoint truncated at t. -/
def rootRangeVonMangoldtPrefix {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) (t : ℕ) : ℂ :=
  ∑ x ∈ rangeLabels A e N hN Q, (labelCoefficient A e N hN L R x : ℂ) *
    (divisorRootPrimePrefix A (preSieveCutoff sieveDimension) (e (.inl 0)) (e (.inl 1)) L x.2 x.1.1 x.1.2 t -
      (LinearSieve.primeDensity x.2 : ℂ) *
        divisorRootPrimePrefix A (preSieveCutoff sieveDimension) (e (.inl 0)) (e (.inl 1)) L 1 x.1.1 x.1.2 t)

/-- Finite partial summation preserves the complete signed root family, on
each of BV, transition and super-square-root carriers. -/
theorem mangoldtRangeRemainder_eq_prefix_transform {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (hLR : L ≤ R) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) :
    (mangoldtRangeRemainder A e N hN L R Q : ℂ) =
      finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
        (rootRangeVonMangoldtPrefix A e N hN L R Q) := by
  rw [mangoldtRangeRemainder_eq_label_Abel A e N hN L R hLR Q hQ]
  have he : rootRangeVonMangoldtPrefix A e N hN L R Q =
      ∑ x ∈ rangeLabels A e N hN Q, (labelCoefficient A e N hN L R x : ℂ) •
        (divisorRootPrimePrefix A (preSieveCutoff sieveDimension) (e (.inl 0)) (e (.inl 1)) L x.2 x.1.1 x.1.2 -
          (LinearSieve.primeDensity x.2 : ℂ) •
            divisorRootPrimePrefix A (preSieveCutoff sieveDimension) (e (.inl 0)) (e (.inl 1)) L 1 x.1.1 x.1.2) := by
    funext t
    simp only [rootRangeVonMangoldtPrefix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [map_smul, map_sub, map_smul]
  simp only [smul_eq_mul, ← divisorRootAbel_eq_transform]

theorem mangoldtRangeRemainder_eq_signed_prefix_Abel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (hLR : L ≤ R) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) :
    (mangoldtRangeRemainder A e N hN L R Q : ℂ) =
      rootRangeVonMangoldtPrefix A e N hN L R Q (A.primeForm (e (.inl 0)) R) /
          (Real.log (A.primeForm (e (.inl 0)) R) : ℂ) +
        ∑ t ∈ Finset.Ico (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R),
          rootRangeVonMangoldtPrefix A e N hN L R Q t *
            ((Real.log t : ℂ)⁻¹ - (Real.log ((t + 1 : ℕ) : ℝ) : ℂ)⁻¹) :=
  mangoldtRangeRemainder_eq_prefix_transform A e N hN L R hLR Q hQ

end

end Erdos287.PairPrimeMoment
