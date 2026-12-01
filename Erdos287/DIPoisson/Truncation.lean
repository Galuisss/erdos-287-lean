import Erdos287.DIPoisson.Block
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-! Exact signed finite-frequency truncation of the actual complete DI block. -/

namespace Erdos287.DIPoisson

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform
open scoped Classical

def finiteFrequencies (H : ℕ) : Finset ℤ := Icc (-(H : ℤ)) H

@[simp] theorem mem_finiteFrequencies (H : ℕ) (h : ℤ) :
    h ∈ finiteFrequencies H ↔ h.natAbs ≤ H := by
  rw [finiteFrequencies, mem_Icc, ← abs_le, ← Int.natCast_natAbs, Int.ofNat_le]

theorem cellFrequency_zero (f g : 𝓢(ℝ, ℂ)) (D C : ℝ) (u v c : ℕ+) (n : ℤ) :
    cellFrequency f g D C u v c n 0 =
      if (u : ℕ).Coprime (cellModulus v c) then
        g ((c : ℝ) / C) * ((D / (cellModulus v c : ℝ)) •
          ((∫ x : ℝ, f x) * Kloosterman.sum (cellModulus v c) 0
            ((n : ZMod (cellModulus v c)) * (u : ZMod (cellModulus v c))⁻¹))) else 0 := by
  simp only [cellFrequency, Int.cast_zero, mul_zero, Poisson.fourier_zero]

theorem blockCount_truncated (f g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (C : ℝ)
    (U V : Finset ℕ+) (F : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) (H : ℕ) :
    blockCount f g D C U V F Cs B =
      (∑ h ∈ finiteFrequencies H, blockFrequency f g D C U V F Cs B h) +
        ∑' h : {h : ℤ // H < h.natAbs}, blockFrequency f g D C U V F Cs B h.val := by
  rw [blockCount_poisson f g hD]
  let e : {h : ℤ // h ∉ finiteFrequencies H} ≃ {h : ℤ // H < h.natAbs} :=
    Equiv.subtypeEquivRight (fun h => by rw [mem_finiteFrequencies, not_le])
  have htail := e.tsum_eq (fun h => blockFrequency f g D C U V F Cs B h.val)
  change (∑' h : {h : ℤ // h ∉ finiteFrequencies H}, blockFrequency f g D C U V F Cs B h.val) =
    ∑' h : {h : ℤ // H < h.natAbs}, blockFrequency f g D C U V F Cs B h.val at htail
  have hsum := ((summable_norm_blockFrequency f g hD C U V F Cs B).of_norm.sum_add_tsum_subtype_compl
    (finiteFrequencies H)).symm
  rwa [htail] at hsum

theorem blockCount_truncation_error (f g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (C : ℝ)
    (U V : Finset ℕ+) (F : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) (H : ℕ) :
    blockCount f g D C U V F Cs B -
        (∑ h ∈ finiteFrequencies H, blockFrequency f g D C U V F Cs B h) =
      ∑' h : {h : ℤ // H < h.natAbs}, blockFrequency f g D C U V F Cs B h.val := by
  rw [blockCount_truncated f g hD C U V F Cs B H, add_sub_cancel_left]

theorem blockCount_truncation_norm_le (f g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (C : ℝ)
    (U V : Finset ℕ+) (F : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) (H : ℕ) :
    ‖blockCount f g D C U V F Cs B -
        (∑ h ∈ finiteFrequencies H, blockFrequency f g D C U V F Cs B h)‖ ≤
      ∑' h : {h : ℤ // H < h.natAbs}, ‖blockFrequency f g D C U V F Cs B h.val‖ := by
  rw [blockCount_truncation_error f g hD C U V F Cs B H]
  exact norm_tsum_le_tsum_norm
    ((summable_norm_blockFrequency f g hD C U V F Cs B).subtype (fun h => H < h.natAbs))

end

end Erdos287.DIPoisson
