import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CompletedClassSource
import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.TranslatedColumn

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

theorem sharedShort_column_exponential_signed (m n h : ℕ) (sign z v : ℝ) :
    typeIISharedExp (-(sign * h) * z) * typeIISharedExp (((m : ℝ) - n) * z * v) =
      typeIISharedExp ((m : ℝ) * z * v) *
        Complex.exp (Complex.I * (((-2 * Real.pi * ((h : ℝ) * (sign * z) + (n : ℝ) * (z * v)) : ℝ)) : ℂ)) := by
  unfold typeIISharedExp
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem sharedShort_mellin_kernel_signed (r : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) (M a sign : ℝ)
    (β γ : ℕ → ℂ) (m n h : ℕ) (p : ℝ × ℝ) (z v : ℝ) :
    typeIISharedMellinKernel r g₁ g₂ M a ((m : ℝ) - n) (sign * h) p z v *
        maskedMellinMatrix (fun _ _ ↦ True) β γ p.1 p.2 m n =
      typeIISharedOuterProfile r g₁ g₂ M a m p z v *
        mellinTwistedCoefficient p.1 β m *
          sharedShortFourierColumn (fun k ↦ star (γ k)) (-2 * Real.pi * p.2) (sign * z) (z * v) n h := by
  have hlog : star (physicalLogPhase (2 * Real.pi * p.2) n) = physicalLogPhase (-2 * Real.pi * p.2) n := by
    simpa only [star_one, one_mul] using typeIIShared_mellin_conjugate (fun _ ↦ 1) p.2 n
  have he := sharedShort_column_exponential_signed m n h sign z v
  have he0 : typeIISharedExp 0 = 1 := by simp [typeIISharedExp]
  simp only [maskedMellinMatrix, ite_true]
  simp only [typeIISharedOuterProfile, typeIISharedMellinKernel, typeIISharedDoubleKernel,
    mellinTwistedCoefficient, star_mul, hlog, sharedShortFourierColumn,
    neg_zero, zero_mul, he0, one_mul]
  calc
    _ = (productWindowMellinKernel g₁ g₂ M 1 1 p.1 p.2 * (((|a| : ℝ) : ℂ) *
        ((𝓕 (twistedSchwartzPhi r (2 * Real.pi * (p.1 - p.2)))) (a * v)))) *
        (typeIISharedExp (-(sign * h) * z) * typeIISharedExp (((m : ℝ) - n) * z * v)) *
        ((physicalLogPhase (2 * Real.pi * p.1) m * β m) *
          (star (γ n) * physicalLogPhase (-2 * Real.pi * p.2) n)) := by ring
    _ = _ := by rw [he]; ring

theorem sharedShort_translated_kernel_signed (g₁ g₂ : 𝓢(ℝ, ℂ))
    {M T Cmin Cmax C t : ℝ} (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ C) (hCC : C ≤ Cmax) (ht : T ≤ |t|) (htt : |t| ≤ 2 * T)
    (δ sign : ℝ) (β γ : ℕ → ℂ) (m n h : ℕ) (p : ℝ × ℝ) (z v : ℝ) :
    typeIISharedTranslatedMellinKernel DICutoff.order g₁ g₂ δ M (M * t / C)
        ((m : ℝ) - n) (sign * h) p z v *
        maskedMellinMatrix (fun _ _ ↦ True) β γ p.1 p.2 m n =
      (typeIISharedProfileWeight g₁ g₂ M T Cmin Cmax p v : ℂ) *
        typeIISharedTranslatedOuterAmplitude g₁ g₂ δ M T Cmin Cmax C t m p z v *
        mellinTwistedCoefficient p.1 β m *
          sharedShortFourierColumn (fun k ↦ star (γ k)) (-2 * Real.pi * p.2) (sign * z) (z * v) n h := by
  have he := sharedShort_mellin_kernel_signed DICutoff.order g₁ g₂ M (M * t / C) sign β γ m n h p z v
  have hf := typeIISharedOuterProfile_factor g₁ g₂ hM hT hCmin hC hCC ht htt m p z v
  calc
    _ = (typeIISharedMellinKernel DICutoff.order g₁ g₂ M (M * t / C)
        ((m : ℝ) - n) (sign * h) p z v *
        maskedMellinMatrix (fun _ _ ↦ True) β γ p.1 p.2 m n) *
        typeIISharedExp (δ * (M * t / C * v)) := by
      unfold typeIISharedTranslatedMellinKernel
      ring
    _ = _ := by rw [he, hf]; unfold typeIISharedTranslatedOuterAmplitude; ring

theorem sharedShort_profile_gated_class_source (g₁ g₂ : 𝓢(ℝ, ℂ))
    {M T Cmin Cmax C t₀ : ℝ} (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ C) (hCC : C ≤ Cmax) (ht₀ : T ≤ |t₀|) (htt : |t₀| ≤ 2 * T)
    (N H : Finset ℕ) (b : PrimitiveBaseGates) (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] (ht : 0 < t) (hb : b.period ∣ Δ * q₁ * q₂)
    (a b₁ b₂ m₀ sign : ℤ) (s : ℕ → ℕ)
    (hgap : ∀ n ∈ N, (n₁ : ℤ) - n = (s n : ℤ) * t)
    (c v : ℕ+) (u r : ℕ) (δ : ℝ) (β γ : ℕ → ℂ) (p : ℝ × ℝ) (z y : ℝ) (scale : ℤ) :
    (∑ nh ∈ sharedShortCompatibleCarrier N H (t * ℓ) n₁,
      sharedShortGatedClassPhase b Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ sign s nh *
        (typeIISharedTranslatedMellinKernel DICutoff.order g₁ g₂ δ M (M * t₀ / C)
          ((n₁ : ℝ) - nh.1) ((sign : ℝ) * nh.2) p z y *
          maskedMellinMatrix (fun _ _ ↦ True) β γ p.1 p.2 n₁ nh.1) *
        Kloosterman.reciprocalPhase (DIPoisson.cellModulus v c) (scale * (nh.2 : ℤ))
          (((u * r : ℕ) : ZMod (DIPoisson.cellModulus v c)) * (nh.1 : ZMod (DIPoisson.cellModulus v c)))) =
      (typeIISharedProfileWeight g₁ g₂ M T Cmin Cmax p y : ℂ) *
        typeIISharedTranslatedOuterAmplitude g₁ g₂ δ M T Cmin Cmax C t₀ n₁ p z y *
        mellinTwistedCoefficient p.1 β n₁ *
        sharedShortCompletedClassRow N H N H b Δ q₁ q₂ r₁ r₂ n₁ t ℓ
          a b₁ b₂ m₀ sign s c v u r (fun n ↦ star (γ n)) (-2 * Real.pi * p.2)
          ((sign : ℝ) * z) (z * y) scale := by
  rw [← sharedShortGatedRow_eq_completed N H b Δ q₁ q₂ r₁ r₂ n₁ t ℓ ht hb
    a b₁ b₂ m₀ sign s hgap]
  rw [mul_sum]
  apply sum_congr rfl
  intro nh hnh
  rw [sharedShort_translated_kernel_signed g₁ g₂ hM hT hCmin hC hCC ht₀ htt]
  unfold sharedShortClassCore
  ring

end

end Erdos287.PairPrimeMoment
