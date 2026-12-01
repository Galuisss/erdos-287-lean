import Erdos287.ClassicalDI.TypeI.Prefix
import Erdos287.ClassicalDI.TypeI.Smoothing.Truncation
import Erdos287.ClassicalDI.Dispersion.GammaFactored.Core

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

def actualFirstSchwartzPoissonSum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (E : Finset FirstLabel) (W : FirstLabel → ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) : ℂ :=
  ∑ l ∈ E, W l * ∑ v ∈ V, β v * actualFirstSchwartzPoisson A e N hN f (ψ v) l.1 l.2.1 l.2.2 v

def actualFirstRamanujanSum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (E : Finset FirstLabel) (W : FirstLabel → ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) (H : FirstLabel → ℝ) : ℂ :=
  ∑ l ∈ E, W l * ∑ v ∈ V, β v * actualFirstRamanujan A e N hN f (ψ v) (H l) l.1 l.2.1 l.2.2 v

def actualFirstSchwartzTailSum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (E : Finset FirstLabel) (W : FirstLabel → ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) (H : FirstLabel → ℝ) : ℂ :=
  ∑ l ∈ E, W l * ∑ v ∈ V, β v * actualFirstSchwartzTail A e N hN f (ψ v) (H l) l.1 l.2.1 l.2.2 v

theorem actualFirstSchwartzPoissonSum_split {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (E : Finset FirstLabel) (W : FirstLabel → ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) (H : FirstLabel → ℝ) :
    actualFirstSchwartzPoissonSum A e N hN f E W V β ψ =
      actualFirstPrincipalSum A e N hN f E W V β ψ H -
        actualFirstRamanujanSum A e N hN f E W V β ψ H +
          actualFirstSchwartzTailSum A e N hN f E W V β ψ H := by
  unfold actualFirstSchwartzPoissonSum actualFirstPrincipalSum actualFirstRamanujanSum actualFirstSchwartzTailSum
  conv_rhs => rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro l hl
  rw [← mul_sub, ← mul_add]
  congr 1
  conv_rhs => rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  rw [← mul_sub, ← mul_add]
  exact congrArg (fun z : ℂ => β v * z)
    (actualFirstSchwartzPoisson_split A e N hN f (ψ v) (H l) l.1 l.2.1 l.2.2 v)

def prefixSchwartzPoisson {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) : ℂ :=
  actualFirstSchwartzPoissonSum A e N hN f (firstPrefixLabels e N hN P T S)
    (firstPrefixWeight g K D) V β ψ

def prefixFirstPrincipal {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) (H : FirstLabel → ℝ) : ℂ :=
  actualFirstPrefixPrincipal A e N hN f g P T S K D V β ψ H

def prefixRamanujan {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) (H : FirstLabel → ℝ) : ℂ :=
  actualFirstRamanujanSum A e N hN f (firstPrefixLabels e N hN P T S)
    (firstPrefixWeight g K D) V β ψ H

def prefixSchwartzTail {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) (H : FirstLabel → ℝ) : ℂ :=
  actualFirstSchwartzTailSum A e N hN f (firstPrefixLabels e N hN P T S)
    (firstPrefixWeight g K D) V β ψ H

theorem prefixSchwartzPoisson_split {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) (H : FirstLabel → ℝ) :
    prefixSchwartzPoisson A e N hN f g P T S K D V β ψ =
      prefixFirstPrincipal A e N hN f g P T S K D V β ψ H -
        prefixRamanujan A e N hN f g P T S K D V β ψ H +
          prefixSchwartzTail A e N hN f g P T S K D V β ψ H :=
  actualFirstSchwartzPoissonSum_split A e N hN f _ _ V β ψ H

theorem unitLabelPoint_schwartz_poisson {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (ψ : 𝓢(ℝ, ℂ)) (B short aux r v : ℕ)
    (hψ : ∀ x : ℝ, x < 0 ∨ (B : ℝ) < x → ψ x = 0) :
    (∑ u ∈ Icc 0 B, ψ u * Dispersion.GammaFactored.unitLabelPoint A e N hN f short aux r (u * v)) =
      actualFirstSchwartzPoisson A e N hN f ψ short aux r v := by
  classical
  unfold Dispersion.GammaFactored.unitLabelPoint actualFirstSchwartzPoisson actualFirstLabelFunctional
  by_cases h : Dispersion.poissonLabelGood A e N short aux r
  · simp only [dite_eq_left h]
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (firstLabelModulus A e short aux r) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus preCutoff A.modulus * aux * (r * short))) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    exact unitRootSchwartz_product_poisson _ _ ψ B _ _ (fun a ha =>
      canonicalPrimeResidue_coprime A preCutoff e aux (r * short) a h.2.1 h.2.2.2.2.1 h.2.2.2.2.2 ha) v hψ
  · simp only [dite_eq_right h, mul_zero, sum_const_zero]

theorem actualFirstSchwartzPoissonSum_eq_physical {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (E : Finset FirstLabel) (W : FirstLabel → ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) (B : ℕ)
    (hψ : ∀ v ∈ V, ∀ x : ℝ, x < 0 ∨ (B : ℝ) < x → ψ v x = 0) :
    actualFirstSchwartzPoissonSum A e N hN f E W V β ψ =
      ∑ l ∈ E, W l * ∑ v ∈ V, β v * ∑ u ∈ Icc 0 B,
        ψ v u * Dispersion.GammaFactored.unitLabelPoint A e N hN f l.1 l.2.1 l.2.2 (u * v) := by
  unfold actualFirstSchwartzPoissonSum
  apply sum_congr rfl
  intro l hl
  congr 1
  apply sum_congr rfl
  intro v hv
  exact congrArg (fun z : ℂ => β v * z)
    (unitLabelPoint_schwartz_poisson A e N hN f (ψ v) B l.1 l.2.1 l.2.2 v (hψ v hv)).symm

end
end Erdos287.ClassicalDI.TypeI
