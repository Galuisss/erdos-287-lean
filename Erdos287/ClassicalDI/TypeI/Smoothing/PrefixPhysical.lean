import Erdos287.ClassicalDI.TypeI.Smoothing.PrefixBounds
import Erdos287.ClassicalDI.TypeI.PrefixExchange

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open scoped SchwartzMap

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  Dispersion.GammaFactored.unitLabelPoint

theorem unitWFCoprimePrefixPoint_eq_labels {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D m : ℕ) :
    Dispersion.GammaFactored.unitWFCoprimePrefixPoint A e N hN f g P T S K D m =
      ∑ l ∈ firstPrefixLabels e N hN P T S, firstPrefixWeight g K D l *
        Dispersion.GammaFactored.unitLabelPoint A e N hN f l.1 l.2.1 l.2.2 m := by
  unfold Dispersion.GammaFactored.unitWFCoprimePrefixPoint
  exact (firstPrefixLabels_sum_eq_moebius e N hN g P T S K D
    (fun l => Dispersion.GammaFactored.unitLabelPoint A e N hN f l.1 l.2.1 l.2.2 m)).symm

def prefixPhysical {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) (B : ℕ) : ℂ :=
  ∑ v ∈ V, β v * ∑ u ∈ Icc 0 B, ψ v u *
    Dispersion.GammaFactored.unitWFCoprimePrefixPoint A e N hN f g P T S K D (u * v)

theorem prefixPhysical_eq_poisson {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) (B : ℕ)
    (hψ : ∀ v ∈ V, ∀ x : ℝ, x < 0 ∨ (B : ℝ) < x → ψ v x = 0) :
    prefixPhysical A e N hN f g P T S K D V β ψ B = prefixSchwartzPoisson A e N hN f g P T S K D V β ψ := by
  unfold prefixSchwartzPoisson
  rw [actualFirstSchwartzPoissonSum_eq_physical _ _ _ _ _ _ _ _ _ _ B hψ]
  unfold prefixPhysical
  simp_rw [unitWFCoprimePrefixPoint_eq_labels, mul_sum]
  rw [sum_comm (s := V) (t := Icc 0 B)]
  simp_rw [sum_comm (s := V) (t := firstPrefixLabels e N hN P T S)]
  rw [sum_comm (s := Icc 0 B) (t := firstPrefixLabels e N hN P T S)]
  apply sum_congr rfl
  intro l hl
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro u hu
  ring

theorem prefixPhysical_split {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) (B : ℕ) (H : FirstLabel → ℝ)
    (hψ : ∀ v ∈ V, ∀ x : ℝ, x < 0 ∨ (B : ℝ) < x → ψ v x = 0) :
    prefixPhysical A e N hN f g P T S K D V β ψ B =
      actualFirstPrefixPrincipal A e N hN f g P T S K D V β ψ H -
        prefixRamanujan A e N hN f g P T S K D V β ψ H +
          prefixSchwartzTail A e N hN f g P T S K D V β ψ H := by
  rw [prefixPhysical_eq_poisson A e N hN f g P T S K D V β ψ B hψ,
    prefixSchwartzPoisson_split]
  rfl

end
end Erdos287.ClassicalDI.TypeI
