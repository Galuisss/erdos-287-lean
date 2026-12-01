import Erdos287.ClassicalDI.TypeI.SupportFilter

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

theorem actualFirstPrefixFourier_norm_dyadic {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (auxBlock mainBlock T S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (M twist H : ℝ) :
    ‖actualFirstPrefixFourier A e N hN f g (actualTypeIPairCarrier e N hN auxBlock mainBlock)
      T S K D V β DICutoff.order M twist (fun _ => H)‖ ≤
      ∑ d ∈ (Icc 1 D).filter (· ≤ K),
      ∑ br ∈ dyadicSlices ((Icc 1 (T / d)).filter (fun r => f (d * r) ≠ 0)),
      ∑ bc ∈ dyadicSlices ((Icc 1 (S / d)).filter (fun c => g (d * c) ≠ 0)),
      ∑ bv ∈ dyadicSlices (V.filter (fun v => β v ≠ 0)),
        ‖actualFirstIntervalBlock A e N hN f g auxBlock d β M twist H
          (fun _ => typeIMainLower N mainBlock) (fun _ => typeIMainUpper N mainBlock)
          (dyadicSlice ((Icc 1 (T / d)).filter (fun r => f (d * r) ≠ 0)) br)
          (dyadicSlice ((Icc 1 (S / d)).filter (fun c => g (d * c) ≠ 0)) bc)
          (dyadicSlice (V.filter (fun v => β v ≠ 0)) bv)‖ := by
  classical
  rw [actualFirstPrefixFourier_eq_interval_blocks]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro d hd
  have hμ : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  rw [norm_mul]
  apply ((mul_le_mul_of_nonneg_right hμ (norm_nonneg _)).trans_eq (one_mul _)).trans
  rw [actualFirstIntervalBlock_filter_support]
  exact actualFirstIntervalBlock_dyadic_norm A e N hN f g auxBlock d β M twist H _ _ _ _ _

theorem actualFirstPrefixPrincipal_norm_mellin {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (hV : ∀ v ∈ V, 0 < v) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ))
    (H : FirstLabel → ℝ) (order : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M)
    (hψ : ∀ v ∈ V, ∀ u : ℝ, ψ v u = DICutoff.schwartzPhi order (u / M) *
      g₁ (Real.log u) * star (g₂ (Real.log (u * v)))) :
    ‖actualFirstPrefixPrincipal A e N hN f g P T S K D V β ψ H‖ ≤
      ∫ p : ℝ × ℝ, ‖(𝓕 g₁) p.1‖ * ‖(𝓕 g₂) p.2‖ *
        ‖actualFirstPrefixFourier A e N hN f g P T S K D V
          (fun v => β v * star (physicalLogPhase (2 * Real.pi * p.2) v)) order M
          (2 * Real.pi * (p.1 - p.2)) H‖ ∂(volume.prod volume) := by
  rw [actualFirstPrefixPrincipal_profile_mellin A e N hN f g P T S K D V hV β ψ H order g₁ g₂ hM hψ]
  simpa only [norm_mul, productWindowMellinKernel_norm] using norm_integral_le_integral_norm
    (fun p : ℝ × ℝ => productWindowMellinKernel g₁ g₂ M 1 1 p.1 p.2 *
      actualFirstPrefixFourier A e N hN f g P T S K D V
        (fun v => β v * star (physicalLogPhase (2 * Real.pi * p.2) v)) order M
        (2 * Real.pi * (p.1 - p.2)) H)

end
end Erdos287.ClassicalDI.TypeI
