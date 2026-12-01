import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ClassCauchy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CorrectionClasses

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def finiteClassWeight {α κ : Type*} (S : Finset α) (key : α → κ) (F : α → ℂ) (c : κ) : ℂ :=
  if h : ∃ p ∈ S, key p = c then F h.choose else 0

theorem finiteClassWeight_norm_le {α κ : Type*} (S : Finset α) (key : α → κ) (F : α → ℂ)
    (hF : ∀ p ∈ S, ‖F p‖ ≤ 1) (c : κ) : ‖finiteClassWeight S key F c‖ ≤ 1 := by
  unfold finiteClassWeight
  split_ifs with h
  · exact hF h.choose h.choose_spec.1
  · simp only [norm_zero, zero_le_one]

theorem finiteClassWeight_eq {α κ : Type*} (S : Finset α) (key : α → κ) (F : α → ℂ)
    (hF : ∀ p ∈ S, ∀ q ∈ S, key p = key q → F p = F q) (p : α) (hp : p ∈ S) :
    finiteClassWeight S key F (key p) = F p := by
  have he : ∃ q ∈ S, key q = key p := ⟨p, hp, rfl⟩
  rw [finiteClassWeight, dif_pos he]
  exact hF he.choose he.choose_spec.1 p hp he.choose_spec.2

def sharedShortCorrectionClassWeight (N H : Finset ℕ) (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] (a b₁ b₂ m₀ : ℤ) (s : ℕ → ℕ) (c : ℕ × ℕ) : ℂ :=
  finiteClassWeight (N ×ˢ H) (sharedShortClassIndex (t * ℓ) (Δ * q₁ * q₂))
    (fun p : ℕ × ℕ ↦ sharedWFRootCorrection Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ p.2 (s p.1) p.1) c

theorem sharedShortCorrectionClassWeight_norm_le (N H : Finset ℕ) (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] (a b₁ b₂ m₀ : ℤ) (s : ℕ → ℕ) (c : ℕ × ℕ) :
    ‖sharedShortCorrectionClassWeight N H Δ q₁ q₂ r₁ r₂ n₁ t ℓ a b₁ b₂ m₀ s c‖ ≤ 1 :=
  finiteClassWeight_norm_le _ _ _ (fun p hp ↦
    (sharedWFRootCorrection_norm Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ p.2 (s p.1) p.1).le) c

theorem sharedShortCorrectionClassWeight_eq (N H : Finset ℕ) (Δ q₁ q₂ r₁ r₂ n₁ t ℓ : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] (ht : 0 < t) (a b₁ b₂ m₀ : ℤ) (s : ℕ → ℕ)
    (hgap : ∀ n ∈ N, (n₁ : ℤ) - n = (s n : ℤ) * t) (p : ℕ × ℕ) (hp : p ∈ N ×ˢ H) :
    sharedShortCorrectionClassWeight N H Δ q₁ q₂ r₁ r₂ n₁ t ℓ a b₁ b₂ m₀ s
      (sharedShortClassIndex (t * ℓ) (Δ * q₁ * q₂) p) =
    sharedWFRootCorrection Δ q₁ q₂ r₁ r₂ n₁ a b₁ b₂ m₀ p.2 (s p.1) p.1 := by
  apply finiteClassWeight_eq _ _ _ _ p hp
  intro p hp q hq he
  have hn : p.1 ≡ q.1 [MOD t * ℓ * (Δ * q₁ * q₂)] := congrArg Prod.fst he
  have hh : p.2 ≡ q.2 [MOD Δ * q₁ * q₂] := congrArg Prod.snd he
  exact sharedWFRootCorrection_complete_classes Δ q₁ q₂ r₁ r₂ n₁ t ℓ ht a b₁ b₂ m₀
    p.2 q.2 (s p.1) (s q.1) p.1 q.1
    (hgap p.1 (mem_product.mp hp).1) (hgap q.1 (mem_product.mp hq).1) hn hh

end

end Erdos287.PairPrimeMoment
