import Erdos287.RootDistributionReduction.PrincipalUnitWindow
import Erdos287.RootDistributionReduction.RetainedCanonicalCenter

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

def canonicalUnitRootWindow {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (aux q : ℕ) [NeZero q]
    (haux : 0 < aux) (hcop : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : q.Coprime (preSieveModulus U A.modulus * aux)) (L R : ℕ) : ℝ := by
  let Q := A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * q)
  letI : NeZero Q := ⟨(Nat.mul_pos (A.primeSlopes_pos _)
    (Nat.mul_pos (Nat.mul_pos (preSieveModulus_pos U A.modulus) haux) (NeZero.pos q))).ne'⟩
  exact ∑ a ∈ retainedAuxiliaryRoots A e aux, retainedRootCoefficient A U e lam aux a hcop *
    rootUnitMangoldtWindow Q (canonicalPrimeResidue A U e aux q a hcop hmain) L R

def canonicalPrincipalRootWindow {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (aux q : ℕ)
    (hcop : aux.Coprime (preSieveModulus U A.modulus)) (L R : ℕ) : ℝ :=
  retainedCanonicalDensity A U e lam aux q hcop *
    (unitMangoldtWindow (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * q)) L R -
      ((R : ℝ) - L))

/-- The original ψ root error equals its genuine HB unit-class center plus
the actual principal-character finite window. -/
theorem canonicalRootClassPsiWindow_unit_center {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (aux q : ℕ) [NeZero q]
    (haux : 0 < aux) (hcop : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : q.Coprime (preSieveModulus U A.modulus * aux)) (L R : ℕ) :
    canonicalRootClassPsiWindow A U e lam aux q hcop hmain L R =
      canonicalUnitRootWindow A U e lam aux q haux hcop hmain L R +
        canonicalPrincipalRootWindow A U e lam aux q hcop L R := by
  letI : NeZero (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * q)) :=
    ⟨(Nat.mul_pos (A.primeSlopes_pos _)
      (Nat.mul_pos (Nat.mul_pos (preSieveModulus_pos U A.modulus) haux) (NeZero.pos q))).ne'⟩
  unfold canonicalRootClassPsiWindow canonicalUnitRootWindow canonicalPrincipalRootWindow retainedCanonicalDensity
  simp_rw [rootMangoldtWindow_unit_center, mul_add]
  rw [sum_add_distrib, sum_mul]
  congr 1
  apply sum_congr rfl
  intro a ha
  ring

attribute [local irreducible] sieveDimension M26

def actualCanonicalUnitRootWindow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (q aux L R : ℕ) : ℝ := by
  classical
  exact if h : actualPoissonLabelGood A e N 1 aux q then
    letI : NeZero q := ⟨(show 0 < q by simpa only [mul_one] using h.2.2.2.1).ne'⟩
    canonicalUnitRootWindow A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) aux q
      (Nat.pos_of_ne_zero h.1.ne_zero) h.2.1 (by simpa only [mul_one] using h.2.2.2.2.1) L R
  else 0

def actualCanonicalPrincipalRootWindow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (q aux L R : ℕ) : ℝ := by
  classical
  exact if h : actualPoissonLabelGood A e N 1 aux q then
    canonicalPrincipalRootWindow A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) aux q h.2.1 L R
  else 0

theorem combinedBVRootWindow_unit_center {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (q aux L R : ℕ) :
    combinedBVRootWindow A e N hN q aux L R =
      actualCanonicalUnitRootWindow A e N hN q aux L R +
        actualCanonicalPrincipalRootWindow A e N hN q aux L R := by
  classical
  unfold combinedBVRootWindow actualCanonicalUnitRootWindow actualCanonicalPrincipalRootWindow
  split_ifs with h
  · letI : NeZero q := ⟨(show 0 < q by simpa only [mul_one] using h.2.2.2.1).ne'⟩
    exact canonicalRootClassPsiWindow_unit_center A _ e _ aux q (Nat.pos_of_ne_zero h.1.ne_zero)
      h.2.1 (by simpa only [mul_one] using h.2.2.2.2.1) L R
  · exact (zero_add 0).symm

def canonicalRetainedUnitPrefixError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (q L R : ℕ) : ℂ :=
  ∑ aux ∈ combinedBVAuxiliaryLabels A e N hN, (actualCanonicalUnitRootWindow A e N hN q aux L R : ℂ)

def canonicalRetainedPrincipalPrefixError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (q L R : ℕ) : ℂ :=
  ∑ aux ∈ combinedBVAuxiliaryLabels A e N hN, (actualCanonicalPrincipalRootWindow A e N hN q aux L R : ℂ)

theorem canonicalRetainedPrefixError_unit_center {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (q L R : ℕ) :
    canonicalRetainedPrefixError A e N hN q L R =
      canonicalRetainedUnitPrefixError A e N hN q L R +
        canonicalRetainedPrincipalPrefixError A e N hN q L R := by
  simp only [canonicalRetainedPrefixError, canonicalRetainedUnitPrefixError,
    canonicalRetainedPrincipalPrefixError, combinedBVRootWindow_unit_center, Complex.ofReal_add, sum_add_distrib]

end

end Erdos287.PairPrimeMoment
