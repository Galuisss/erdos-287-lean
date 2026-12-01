import Erdos287.ClassicalDI.TypeI.Outer.Phase

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension DICutoff.order

def outerIntervalSum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (auxBlock mainBlock T S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (M H : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ d ∈ (Icc 1 D).filter (· ≤ K),
    ∑ br ∈ dyadicSlices ((Icc 1 (T / d)).filter (fun r => f (d * r) ≠ 0)),
    ∑ bc ∈ dyadicSlices ((Icc 1 (S / d)).filter (fun c => g (d * c) ≠ 0)),
    ∑ bv ∈ dyadicSlices (V.filter (fun v => β v ≠ 0)),
      ‖actualFirstIntervalBlock A e N hN f g auxBlock d (outerLogTwist β p.2)
        M (2 * Real.pi * (p.1 - p.2)) H
        (fun _ => typeIMainLower N mainBlock) (fun _ => typeIMainUpper N mainBlock)
        (dyadicSlice ((Icc 1 (T / d)).filter (fun r => f (d * r) ≠ 0)) br)
        (dyadicSlice ((Icc 1 (S / d)).filter (fun c => g (d * c) ≠ 0)) bc)
        (dyadicSlice (V.filter (fun v => β v ≠ 0)) bv)‖

theorem actualFirstIntervalBlock_kernel_integrable {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (auxBlock d : ℕ) (β : ℕ → ℂ) {M : ℝ} (hM : 0 < M) (H : ℝ)
    (L U : ℕ → ℕ) (R C V : Finset ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) :
    Integrable (fun p : ℝ × ℝ => productWindowMellinKernel g₁ g₂ M 1 1 p.1 p.2 *
      actualFirstIntervalBlock A e N hN f g auxBlock d (outerLogTwist β p.2)
        M (2 * Real.pi * (p.1 - p.2)) H L U R C V) (volume.prod volume) := by
  classical
  have hi (r c v : ℕ) (a : ActualAux A e N hN auxBlock) :
      Integrable (fun p : ℝ × ℝ => (squarefreeArithmeticFactor g (d * c) * β v) *
        (productWindowMellinKernel g₁ g₂ M 1 v p.1 p.2 *
          (if L a.val < (d * r) * (d * c) ∧ (d * r) * (d * c) ≤ U a.val then
            actualFirstFourierModel A e N hN f DICutoff.order M (2 * Real.pi * (p.1 - p.2)) H
              (d * c) a.val (d * r) v else 0))) (volume.prod volume) := by
    split_ifs
    · exact (actualFirstFourierModel_integrable A e N hN f DICutoff.order hM H (d * c) a.val (d * r) v g₁ g₂).const_mul _
    · simp only [mul_zero]
      exact integrable_zero _ _ _
  have hh := integrable_finsetSum R (fun r _ => integrable_finsetSum C (fun c _ =>
    integrable_finsetSum V (fun v _ => integrable_finsetSum (univ : Finset (ActualAux A e N hN auxBlock)) (fun a _ => hi r c v a))))
  convert hh using 1
  funext p
  rw [actualFirstIntervalBlock_eq_atoms]
  unfold actualFirstIntervalAtom
  simp only [mul_sum]
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro a ha
  rw [productWindowMellinKernel_short_split g₁ g₂ M (v : ℝ) p.1 p.2]
  unfold outerLogTwist
  ring

theorem actualFirstIntervalBlock_weighted_norm_integrable {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (auxBlock d : ℕ) (β : ℕ → ℂ) {M : ℝ} (hM : 0 < M) (H : ℝ)
    (L U : ℕ → ℕ) (R C V : Finset ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) :
    Integrable (fun p : ℝ × ℝ => ‖(𝓕 g₁) p.1‖ * ‖(𝓕 g₂) p.2‖ *
      ‖actualFirstIntervalBlock A e N hN f g auxBlock d (outerLogTwist β p.2)
        M (2 * Real.pi * (p.1 - p.2)) H L U R C V‖) (volume.prod volume) := by
  simpa only [norm_mul, productWindowMellinKernel_norm] using
    (actualFirstIntervalBlock_kernel_integrable A e N hN f g auxBlock d β hM H L U R C V g₁ g₂).norm

theorem outerIntervalSum_integrable {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (auxBlock mainBlock T S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) {M : ℝ} (hM : 0 < M) (H : ℝ) (g₁ g₂ : 𝓢(ℝ, ℂ)) :
    Integrable (fun p : ℝ × ℝ => ‖(𝓕 g₁) p.1‖ * ‖(𝓕 g₂) p.2‖ *
      outerIntervalSum A e N hN f g auxBlock mainBlock T S K D V β M H p) (volume.prod volume) := by
  classical
  simp only [outerIntervalSum, mul_sum]
  apply integrable_finsetSum
  intro d hd
  apply integrable_finsetSum
  intro br hbr
  apply integrable_finsetSum
  intro bc hbc
  apply integrable_finsetSum
  intro bv hbv
  exact actualFirstIntervalBlock_weighted_norm_integrable A e N hN f g auxBlock d β hM H _ _ _ _ _ g₁ g₂

theorem actualFirstPrefixPrincipal_norm_interval_integral {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (auxBlock mainBlock T S K D : ℕ)
    (V : Finset ℕ) (hV : ∀ v ∈ V, 0 < v) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ))
    (H : ℝ) (g₁ g₂ : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M)
    (hψ : ∀ v ∈ V, ∀ u : ℝ, ψ v u = DICutoff.schwartzPhi DICutoff.order (u / M) *
      g₁ (Real.log u) * star (g₂ (Real.log (u * v)))) :
    ‖actualFirstPrefixPrincipal A e N hN f g (actualTypeIPairCarrier e N hN auxBlock mainBlock)
      T S K D V β ψ (fun _ => H)‖ ≤
      ∫ p : ℝ × ℝ, ‖(𝓕 g₁) p.1‖ * ‖(𝓕 g₂) p.2‖ *
        outerIntervalSum A e N hN f g auxBlock mainBlock T S K D V β M H p ∂(volume.prod volume) := by
  apply (actualFirstPrefixPrincipal_norm_mellin A e N hN f g _ T S K D V hV β ψ _
    DICutoff.order g₁ g₂ hM hψ).trans
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
    (outerIntervalSum_integrable A e N hN f g auxBlock mainBlock T S K D V β hM H g₁ g₂)
  apply Filter.Eventually.of_forall
  intro p
  have hh := actualFirstPrefixFourier_norm_dyadic A e N hN f g auxBlock mainBlock T S K D
    V (outerLogTwist β p.2) M (2 * Real.pi * (p.1 - p.2)) H
  simp only [outerLogTwist_filter] at hh
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end
end Erdos287.ClassicalDI.TypeI
