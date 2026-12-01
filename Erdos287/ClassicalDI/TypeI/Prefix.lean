import Erdos287.ClassicalDI.TypeI.FirstMellin
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.PrefixMellinIntegrable
import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.MoebiusIdentity

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

abbrev FirstLabel := ℕ × (ℕ × ℕ)

def firstPrefixLabels {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : 1 < N) (P : Finset (ℕ × ℕ)) (T S : ℕ) : Finset FirstLabel := by
  classical
  exact ((Icc 1 S) ×ˢ (retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support ×ˢ Icc 1 T)).filter
    (fun l => (l.2.2 * l.1, l.2.1) ∈ P)

def firstPrefixWeight (g : ArithmeticFunction ℂ) (K D : ℕ) (l : FirstLabel) : ℂ :=
  squarefreeArithmeticFactor g l.1 * commonMoebiusPrefix K D l.2.2 l.1

def actualFirstPrincipalSum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (E : Finset FirstLabel) (W : FirstLabel → ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) (H : FirstLabel → ℝ) : ℂ :=
  ∑ l ∈ E, W l * ∑ v ∈ V, β v * actualFirstPrincipal A e N hN f (ψ v) (H l) l.1 l.2.1 l.2.2 v

def actualFirstFourierSum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (E : Finset FirstLabel) (W : FirstLabel → ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (order : ℕ) (M twist : ℝ) (H : FirstLabel → ℝ) : ℂ :=
  ∑ l ∈ E, W l * ∑ v ∈ V, β v *
    actualFirstFourierModel A e N hN f order M twist (H l) l.1 l.2.1 l.2.2 v

def actualFirstPrefixPrincipal {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) (H : FirstLabel → ℝ) : ℂ :=
  actualFirstPrincipalSum A e N hN f (firstPrefixLabels e N hN P T S)
    (firstPrefixWeight g K D) V β ψ H

theorem actualFirstPrincipalSum_profile_mellin {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (E : Finset FirstLabel) (W : FirstLabel → ℂ)
    (V : Finset ℕ) (hV : ∀ v ∈ V, 0 < v) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ))
    (H : FirstLabel → ℝ) (order : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M)
    (hψ : ∀ v ∈ V, ∀ u : ℝ, ψ v u = DICutoff.schwartzPhi order (u / M) *
      g₁ (Real.log u) * star (g₂ (Real.log (u * v)))) :
    actualFirstPrincipalSum A e N hN f E W V β ψ H =
      ∫ p : ℝ × ℝ, productWindowMellinKernel g₁ g₂ M 1 1 p.1 p.2 *
        actualFirstFourierSum A e N hN f E W V
          (fun v => β v * star (physicalLogPhase (2 * Real.pi * p.2) v)) order M
          (2 * Real.pi * (p.1 - p.2)) H ∂(volume.prod volume) := by
  unfold actualFirstPrincipalSum actualFirstFourierSum
  apply finite_label_mellin_exchange
  · intro l hl v hv
    exact actualFirstFourierModel_integrable A e N hN f order hM (H l) l.1 l.2.1 l.2.2 v g₁ g₂
  · intro l hl v hv
    exact actualFirstPrincipal_profile_mellin A e N hN f order hM (H l) l.1 l.2.1 l.2.2 v
      (hV v hv) g₁ g₂ (ψ v) (hψ v hv)

theorem actualFirstFourierSum_integrable {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (E : Finset FirstLabel) (W : FirstLabel → ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (H : FirstLabel → ℝ) (order : ℕ)
    (g₁ g₂ : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M) :
    Integrable (fun p : ℝ × ℝ => productWindowMellinKernel g₁ g₂ M 1 1 p.1 p.2 *
      actualFirstFourierSum A e N hN f E W V
        (fun v => β v * star (physicalLogPhase (2 * Real.pi * p.2) v)) order M
        (2 * Real.pi * (p.1 - p.2)) H) (volume.prod volume) := by
  unfold actualFirstFourierSum
  apply finite_label_model_integrable
  intro l hl v hv
  exact actualFirstFourierModel_integrable A e N hN f order hM (H l) l.1 l.2.1 l.2.2 v g₁ g₂

theorem actualFirstPrincipalSum_joint_mellin {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (E : Finset FirstLabel) (W : FirstLabel → ℂ)
    (V : Finset ℕ) (hV : ∀ v ∈ V, 0 < v) (β : ℕ → ℂ) (H : FirstLabel → ℝ)
    (order j i L R : ℕ) (hL : 0 < L) (hR : 0 < R)
    {wM wX X Y M : ℝ} (hwM : 0 < wM) (hwX : 0 < wX) (hX : 0 < X) (hY : 0 < Y)
    (hM : 0 < M) (hML : M ≤ L) (hRM : (R : ℝ) ≤ 4 * M) :
    let g₁ := typeIHBLogWindowSchwartz order (L := (L : ℝ)) (R := (R : ℝ)) hwM
      (by exact_mod_cast hL) (by exact_mod_cast hR) j i
    let g₂ := typeILogWindowSchwartz order hwX hX hY
    actualFirstPrincipalSum A e N hN f E W V β
      (fun v => typeIJointSchwartz order hwM wX j i L R hL X Y v) H =
      ∫ p : ℝ × ℝ, productWindowMellinKernel g₁ g₂ M 1 1 p.1 p.2 *
        actualFirstFourierSum A e N hN f E W V
          (fun v => β v * star (physicalLogPhase (2 * Real.pi * p.2) v)) order M
          (2 * Real.pi * (p.1 - p.2)) H ∂(volume.prod volume) := by
  intro g₁ g₂
  apply actualFirstPrincipalSum_profile_mellin A e N hN f E W V hV β _ H order g₁ g₂ hM
  intro v hv u
  exact typeIJointSchwartz_eq_log_profiles order hwM hwX hX hY j i L R hL hR hM hML hRM
    (by exact_mod_cast hV v hv) u

end
end Erdos287.ClassicalDI.TypeI
