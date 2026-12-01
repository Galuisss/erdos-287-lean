import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CompletedClassSource
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativePhysicalBlock

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sharedShortProductColumn typeISecondNativeKernel
set_option maxHeartbeats 80000

def sharedShortNativeLevel (u : ℕ+) (K : Finset ℕ) (hK : ∀ k ∈ K, 0 < k) (k : {k // k ∈ K}) : ℕ+ :=
  ⟨(u : ℕ) * k.val, Nat.mul_pos u.pos (hK k.val k.property)⟩

theorem sharedShortNativeLevel_attach (u : ℕ+) (K : Finset ℕ) (hK : ∀ k ∈ K, 0 < k)
    (F : ℕ → ℕ → ℂ) :
    (∑ k ∈ K, F k ((u : ℕ) * k)) =
      ∑ k ∈ K.attach, F k.val (sharedShortNativeLevel u K hK k) := by
  simp only [sharedShortNativeLevel, PNat.mk_coe]
  exact (sum_attach K (fun k ↦ F k ((u : ℕ) * k))).symm

def sharedShortNativeLevels (u : ℕ+) (K : Finset ℕ) (hK : ∀ k ∈ K, 0 < k) : Finset ℕ+ :=
  K.attach.image (sharedShortNativeLevel u K hK)

def sharedShortNativeLevelColumn (u : ℕ+) (K : Finset ℕ) (hK : ∀ k ∈ K, 0 < k)
    (N H : Finset ℕ) (D J : ℕ) (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) (level : ℕ+) (w : ℤ) : ℂ :=
  ∑ k ∈ K.attach.filter (fun k ↦ sharedShortNativeLevel u K hK k = level),
    sharedShortProductColumn N H D J β τ z y scale k.val w

theorem sharedShortNativeLevelColumn_pairing (u : ℕ+) (K : Finset ℕ) (hK : ∀ k ∈ K, 0 < k)
    (N H : Finset ℕ) (D J : ℕ) (β : ℕ → ℂ) (τ z y : ℝ) (scale w : ℤ) (F : ℕ+ → ℂ) :
    (∑ k ∈ K.attach, sharedShortProductColumn N H D J β τ z y scale k.val w *
      F (sharedShortNativeLevel u K hK k)) =
      ∑ level ∈ sharedShortNativeLevels u K hK,
        sharedShortNativeLevelColumn u K hK N H D J β τ z y scale level w * F level := by
  rw [← sum_fiberwise_of_maps_to
    (fun k hk ↦ mem_image.mpr ⟨k, hk, rfl⟩ : ∀ k ∈ K.attach,
      sharedShortNativeLevel u K hK k ∈ sharedShortNativeLevels u K hK)]
  apply sum_congr rfl
  intro level hlevel
  rw [sharedShortNativeLevelColumn, sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [(mem_filter.mp hk).2]

def sharedShortSmoothedProductSource (ψ g : 𝓢(ℝ, ℂ)) (D₀ C : ℝ)
    (u v : ℕ+) (K : Finset ℕ) (W : Finset ℤ) (Cs : Finset ℕ+)
    (N H : Finset ℕ) (D J : ℕ) (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) : ℂ :=
  ∑ k ∈ K, ∑ w ∈ W, sharedShortProductColumn N H D J β τ z y scale k w *
    ∑ c ∈ Cs, g ((c : ℝ) / C) *
      ∑' r : ℤ, typeISecondNativeKernel c v ((u : ℕ) * k) w r * ψ ((r : ℝ) / D₀)

theorem sharedShortSmoothedProductSource_eq_blockCount (ψ g : 𝓢(ℝ, ℂ)) (D₀ C : ℝ)
    (u v : ℕ+) (K : Finset ℕ) (hK : ∀ k ∈ K, 0 < k) (W : Finset ℤ) (Cs : Finset ℕ+)
    (N H : Finset ℕ) (D J : ℕ) (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) :
    sharedShortSmoothedProductSource ψ g D₀ C u v K W Cs N H D J β τ z y scale =
      DIPoisson.blockCount ψ g D₀ C (sharedShortNativeLevels u K hK) {v} W Cs
        (fun level _ w ↦ sharedShortNativeLevelColumn u K hK N H D J β τ z y scale level w) := by
  rw [← sharedShortPhysicalBlock_eq_blockCount]
  simp only [sharedShortPhysicalBlock, sum_singleton]
  conv_rhs => rw [sum_comm]
  unfold sharedShortSmoothedProductSource
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  calc
    _ = ∑ k ∈ K.attach, sharedShortProductColumn N H D J β τ z y scale k.val w *
        ∑ c ∈ Cs, g ((c : ℝ) / C) *
          ∑' r : ℤ, typeISecondNativeKernel c v (sharedShortNativeLevel u K hK k) w r * ψ ((r : ℝ) / D₀) := by
      exact sharedShortNativeLevel_attach u K hK (fun k j ↦
        sharedShortProductColumn N H D J β τ z y scale k w *
          ∑ c ∈ Cs, g ((c : ℝ) / C) *
            ∑' r : ℤ, typeISecondNativeKernel c v j w r * ψ ((r : ℝ) / D₀))
    _ = _ := sharedShortNativeLevelColumn_pairing u K hK N H D J β τ z y scale w
      (fun level ↦ ∑ c ∈ Cs, g ((c : ℝ) / C) *
        ∑' r : ℤ, typeISecondNativeKernel c v level w r * ψ ((r : ℝ) / D₀))

theorem sharedShortSmoothedProductSource_poisson (ψ g : 𝓢(ℝ, ℂ)) {D₀ : ℝ} (hD₀ : 0 < D₀) (C : ℝ)
    (u v : ℕ+) (K : Finset ℕ) (hK : ∀ k ∈ K, 0 < k) (W : Finset ℤ) (Cs : Finset ℕ+)
    (N H : Finset ℕ) (D J : ℕ) (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) :
    sharedShortSmoothedProductSource ψ g D₀ C u v K W Cs N H D J β τ z y scale =
      ∑' h : ℤ, DIPoisson.blockFrequency ψ g D₀ C (sharedShortNativeLevels u K hK) {v} W Cs
        (fun level _ w ↦ sharedShortNativeLevelColumn u K hK N H D J β τ z y scale level w) h := by
  rw [sharedShortSmoothedProductSource_eq_blockCount ψ g D₀ C u v K hK W Cs N H D J β τ z y scale]
  exact DIPoisson.blockCount_poisson ψ g hD₀ C _ _ _ _ _

theorem sharedShortSmoothedProductSource_sub_zero (ψ g : 𝓢(ℝ, ℂ)) {D₀ : ℝ} (hD₀ : 0 < D₀) (C : ℝ)
    (u v : ℕ+) (K : Finset ℕ) (hK : ∀ k ∈ K, 0 < k) (W : Finset ℤ) (Cs : Finset ℕ+)
    (N H : Finset ℕ) (D J : ℕ) (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) :
    sharedShortSmoothedProductSource ψ g D₀ C u v K W Cs N H D J β τ z y scale -
      DIPoisson.blockFrequency ψ g D₀ C (sharedShortNativeLevels u K hK) {v} W Cs
        (fun level _ w ↦ sharedShortNativeLevelColumn u K hK N H D J β τ z y scale level w) 0 =
      ∑' h : ℤ, DIPoisson.blockNonzero ψ g D₀ C (sharedShortNativeLevels u K hK) {v} W Cs
        (fun level _ w ↦ sharedShortNativeLevelColumn u K hK N H D J β τ z y scale level w) h := by
  rw [sharedShortSmoothedProductSource_eq_blockCount ψ g D₀ C u v K hK W Cs N H D J β τ z y scale]
  exact DIPoisson.blockCount_sub_zero ψ g hD₀ C _ _ _ _ _

end

end Erdos287.PairPrimeMoment
