import Erdos287.DIPoisson

/-! Complete finite DI blocks with exact zero and nonzero frequency separation. -/

namespace Erdos287.DIPoisson

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform
open scoped Classical

def cellModulus (v c : ℕ+) : ℕ := (v * c : ℕ+)

instance cellModulus_neZero (v c : ℕ+) : NeZero (cellModulus v c) :=
  ⟨(v * c).ne_zero⟩

def cellCount (f g : 𝓢(ℝ, ℂ)) (D C : ℝ) (u v c : ℕ+) (n : ℤ) : ℂ :=
  if (u : ℕ).Coprime (cellModulus v c) then
    g ((c : ℝ) / C) * ∑' d : ℤ, if IsUnit (d : ZMod (cellModulus v c)) then
      ZMod.stdAddChar ((n : ZMod (cellModulus v c)) * (u : ZMod (cellModulus v c))⁻¹ *
        (d : ZMod (cellModulus v c))⁻¹) * f ((d : ℝ) / D) else 0
  else 0

def cellFrequency (f g : 𝓢(ℝ, ℂ)) (D C : ℝ) (u v c : ℕ+) (n h : ℤ) : ℂ :=
  if (u : ℕ).Coprime (cellModulus v c) then
    g ((c : ℝ) / C) * ((D / (cellModulus v c : ℝ)) •
      ((𝓕 f) ((D / (cellModulus v c : ℝ)) * h) *
        Kloosterman.sum (cellModulus v c) (h : ZMod (cellModulus v c))
          ((n : ZMod (cellModulus v c)) * (u : ZMod (cellModulus v c))⁻¹)))
  else 0

theorem cellCount_poisson (f g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D)
    (C : ℝ) (u v c : ℕ+) (n : ℤ) :
    cellCount f g D C u v c n = ∑' h : ℤ, cellFrequency f g D C u v c n h := by
  by_cases hcop : (u : ℕ).Coprime (cellModulus v c)
  · simp only [cellCount, cellFrequency, if_pos hcop]
    rw [rescaled_reciprocal_poisson f hD, ← tsum_const_smul'', ← tsum_mul_left]
  · simp only [cellCount, cellFrequency, if_neg hcop, tsum_zero]

theorem summable_norm_cellFrequency (f g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D)
    (C : ℝ) (u v c : ℕ+) (n : ℤ) :
    Summable (fun h : ℤ => ‖cellFrequency f g D C u v c n h‖) := by
  by_cases hcop : (u : ℕ).Coprime (cellModulus v c)
  · have hs := ((summable_norm_rescaled_frequency f hD
        ((n : ZMod (cellModulus v c)) * (u : ZMod (cellModulus v c))⁻¹)).of_norm.const_smul
          (D / (cellModulus v c : ℝ))).mul_left (g ((c : ℝ) / C))
    simpa only [cellFrequency, if_pos hcop] using hs.norm
  · simp only [cellFrequency, if_neg hcop, norm_zero]
    exact summable_zero

abbrev CellIndex := (ℕ+ × ℕ+) × (ℤ × ℕ+)

def blockCells (U V : Finset ℕ+) (F : Finset ℤ) (C : Finset ℕ+) : Finset CellIndex :=
  (U ×ˢ V) ×ˢ (F ×ˢ C)

def blockCount (f g : 𝓢(ℝ, ℂ)) (D C : ℝ) (U V : Finset ℕ+) (F : Finset ℤ)
    (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) : ℂ :=
  ∑ a ∈ blockCells U V F Cs,
    B a.1.1 a.1.2 a.2.1 * cellCount f g D C a.1.1 a.1.2 a.2.2 a.2.1

def blockFrequency (f g : 𝓢(ℝ, ℂ)) (D C : ℝ) (U V : Finset ℕ+) (F : Finset ℤ)
    (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) (h : ℤ) : ℂ :=
  ∑ a ∈ blockCells U V F Cs,
    B a.1.1 a.1.2 a.2.1 * cellFrequency f g D C a.1.1 a.1.2 a.2.2 a.2.1 h

theorem blockCount_poisson (f g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (C : ℝ)
    (U V : Finset ℕ+) (F : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    blockCount f g D C U V F Cs B = ∑' h : ℤ, blockFrequency f g D C U V F Cs B h := by
  rw [blockCount]
  simp_rw [cellCount_poisson f g hD]
  unfold blockFrequency
  rw [Summable.tsum_finsetSum (s := blockCells U V F Cs) (fun (a : CellIndex) ha =>
    (summable_norm_cellFrequency f g hD C a.1.1 a.1.2 a.2.2 a.2.1).of_norm.mul_left
      (B a.1.1 a.1.2 a.2.1))]
  simp_rw [tsum_mul_left]

theorem summable_norm_blockFrequency (f g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (C : ℝ)
    (U V : Finset ℕ+) (F : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    Summable (fun h : ℤ => ‖blockFrequency f g D C U V F Cs B h‖) := by
  exact (summable_sum (s := blockCells U V F Cs) (fun a ha =>
    (summable_norm_cellFrequency f g hD C a.1.1 a.1.2 a.2.2 a.2.1).of_norm.mul_left
      (B a.1.1 a.1.2 a.2.1))).norm

def blockNonzero (f g : 𝓢(ℝ, ℂ)) (D C : ℝ) (U V : Finset ℕ+) (F : Finset ℤ)
    (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else blockFrequency f g D C U V F Cs B h

theorem blockCount_sub_zero (f g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (C : ℝ)
    (U V : Finset ℕ+) (F : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    blockCount f g D C U V F Cs B - blockFrequency f g D C U V F Cs B 0 =
      ∑' h : ℤ, blockNonzero f g D C U V F Cs B h := by
  let G := blockFrequency f g D C U V F Cs B
  have hs : Summable (Function.update G 0 0) :=
    (summable_norm_blockFrequency f g hD C U V F Cs B).of_norm.update 0 0
  rw [blockCount_poisson f g hD, Summable.tsum_eq_add_tsum_ite' 0 hs]
  simp only [G, blockNonzero, add_sub_cancel_left]

end

end Erdos287.DIPoisson
