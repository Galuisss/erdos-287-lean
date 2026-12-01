import Erdos287.ClassicalDI.TypeI.Gram.Classes

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open Finset Erdos287.PairPrimeMoment Erdos287.DIMellin

set_option backward.isDefEq.respectTransparency false

def activeModulusIndices (d : ℕ) (R : Finset ℕ) (Jv : ℕ) : Finset ℕ :=
  (range (Jv + 1)).filter (fun j => ∃ r ∈ R, ∃ s ∈ R,
    d ^ 2 * r * s ∈ frequencyWindow (secondHWindowScale j))

theorem mem_activeModulusIndices {d Jv j : ℕ} {R : Finset ℕ} :
    j ∈ activeModulusIndices d R Jv ↔ j ∈ range (Jv + 1) ∧
      ∃ r ∈ R, ∃ s ∈ R, d ^ 2 * r * s ∈ frequencyWindow (secondHWindowScale j) := by
  simp only [activeModulusIndices, mem_filter]

theorem nativeB_zero_of_inactive (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) (Jv jv : ℕ)
    (hjv : jv ∈ range (Jv + 1)) (hact : jv ∉ activeModulusIndices d R Jv)
    (v : ℕ+) (hv : v ∈ typeISecondWindowPNats (secondHWindowScale jv)) (w : ℤ) :
    typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v w = 0 := by
  by_contra hB
  have hmod := (typeIFirstNativeB_nonzero_support f d R₀ H₀ ξ R H F α β A v w hB).1
  obtain ⟨p, hp, he⟩ := mem_image.mp (mem_subtype.mp hmod)
  have hr := (mem_product.mp (mem_filter.mp (mem_product.mp hp).1).1).1
  have hs := (mem_product.mp (mem_filter.mp (mem_product.mp hp).2).1).1
  apply hact
  apply mem_activeModulusIndices.mpr
  refine ⟨hjv, p.1.1, hr, p.2.1, hs, ?_⟩
  change d ^ 2 * p.1.1 * p.2.1 ∈ frequencyWindow (secondHWindowScale jv)
  change d ^ 2 * p.1.1 * p.2.1 = (v : ℕ) at he
  rw [he]
  exact mem_subtype.mp hv

theorem nativeSignedSource_zero_of_inactive (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) (D C : ℝ) (u : ℕ+)
    (Jv jv : ℕ) (negative : Bool) (jw : ℕ)
    (hjv : jv ∈ range (Jv + 1)) (hact : jv ∉ activeModulusIndices d R Jv) :
    nativeSignedSource f d R₀ H₀ ξ R H F α β A D C u jv negative jw = 0 := by
  unfold nativeSignedSource typeISecondSource
  apply sum_eq_zero
  intro v hv
  apply sum_eq_zero
  intro w _
  simp only [nativeB_zero_of_inactive f d R₀ H₀ ξ R H F α β A Jv jv hjv hact v hv w, zero_mul]

theorem activeModulusIndices_bounds {d R₀ Jv jv : ℕ} {R : Finset ℕ}
    (hR : R ⊆ Ico R₀ (2 * R₀)) (hjv : jv ∈ activeModulusIndices d R Jv) :
    ((d : ℝ) * R₀) ^ 2 / 2 ≤ secondHWindowScale jv ∧
      secondHWindowScale jv ≤ 4 * ((d : ℝ) * R₀) ^ 2 := by
  obtain ⟨_, r, hr, s, hs, hvs⟩ := mem_activeModulusIndices.mp hjv
  have hrr := mem_Ico.mp (hR hr)
  have hss := mem_Ico.mp (hR hs)
  have hlo : d ^ 2 * R₀ * R₀ ≤ d ^ 2 * r * s :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hrr.1) hss.1
  have hhi : d ^ 2 * r * s ≤ d ^ 2 * (2 * R₀) * (2 * R₀) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hrr.2.le) hss.2.le
  have hscale := frequencyWindow_bounds (zero_le_one.trans (secondHWindowScale_one_le jv)) hvs
  have hloR : ((d : ℝ) * R₀) ^ 2 ≤ (d ^ 2 * r * s : ℕ) := by
    have hh : ((d ^ 2 * R₀ * R₀ : ℕ) : ℝ) ≤ (d ^ 2 * r * s : ℕ) := by exact_mod_cast hlo
    convert hh using 1 <;>
      push_cast <;> ring
  have hhiR : ((d ^ 2 * r * s : ℕ) : ℝ) ≤ 4 * ((d : ℝ) * R₀) ^ 2 := by
    have hh : ((d ^ 2 * r * s : ℕ) : ℝ) ≤ (d ^ 2 * (2 * R₀) * (2 * R₀) : ℕ) := by exact_mod_cast hhi
    convert hh using 1 <;>
      push_cast <;> ring
  constructor <;> linarith

theorem cutoffSquareSource_active_dyadic (f : ArithmeticFunction ℂ) (d : ℕ) (hd : 0 < d)
    (R₀ H₀ ξ : ℝ) (R H : Finset ℕ) (hR : ∀ r ∈ R, 0 < r)
    (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) {D : ℝ} (hD : 0 < D)
    (C : ℝ) (u : ℕ+) (Jv Jw : ℕ)
    (hVs : typeISecondNativeModuli d R H F α β ⊆ typeISecondInitialPNats (secondHWindowEnd Jv))
    (hWs : typeISecondNativeFrequencies A R H F α β ⊆ DIPoisson.finiteFrequencies (secondHWindowEnd Jw)) :
    typeISecondCutoffSquareSource f d R₀ H₀ ξ R H F α β A
      (DICutoff.schwartzPhi DICutoff.order) D C u (typeISecondCompactPNats C) =
      typeISecondSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C u (typeISecondInitialPNats (secondHWindowEnd Jv)) {0} (typeISecondCompactPNats C)
        (fun v w => typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v w) +
      ∑ jv ∈ activeModulusIndices d R Jv, ∑ negative : Bool, ∑ jw ∈ range (Jw + 1),
        nativeSignedSource f d R₀ H₀ ξ R H F α β A D C u jv negative jw := by
  rw [cutoffSquareSource_native_dyadic f d hd R₀ H₀ ξ R H hR F α β A hD C u Jv Jw hVs hWs]
  congr 1
  symm
  apply sum_subset (filter_subset _ _)
  intro jv hjv hnot
  simp only [nativeSignedSource_zero_of_inactive f d R₀ H₀ ξ R H F α β A D C u Jv jv _ _ hjv hnot,
    sum_const_zero]

end

end Erdos287.ClassicalDI.TypeI.Gram
