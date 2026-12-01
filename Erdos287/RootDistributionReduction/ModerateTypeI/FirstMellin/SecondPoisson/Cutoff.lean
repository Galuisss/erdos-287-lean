import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Native
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Mixed

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

theorem typeISecondNativeKernel_cutoff_finite_nat {D : ℝ} (hD : 0 < D)
    (c v : ℕ+) (u : ℕ) (w : ℤ) :
    (∑' n : ℤ, typeISecondNativeKernel c v u w n *
      DICutoff.schwartzPhi DICutoff.order ((n : ℝ) / D)) =
      ∑ n ∈ Icc 0 ⌈5 * D⌉₊, typeIFirstNativeKernel c (u * n) v w *
        DICutoff.schwartzPhi DICutoff.order ((n : ℝ) / D) := by
  classical
  rw [sum_nat_Icc_eq_int_Icc]
  rw [tsum_eq_sum (s := Icc (0 : ℤ) (⌈5 * D⌉₊ : ℤ))]
  · apply sum_congr rfl
    intro n hn
    have hn0 := (mem_Icc.mp hn).1
    have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn0
    have hreal : (n.toNat : ℝ) = n := by exact_mod_cast hcast
    rw [← hcast, typeISecondNativeKernel_nat]
    simp only [Int.cast_natCast, Int.toNat_natCast]
  · intro n hn
    have hn' : ¬(0 ≤ n ∧ n ≤ (⌈5 * D⌉₊ : ℤ)) := fun h ↦ hn (mem_Icc.mpr h)
    rcases not_and_or.mp hn' with hlo | hhi
    · have hn0 : (n : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hlo
      have hr : (n : ℝ) / D ≤ 1 / 2 := (div_le_iff₀ hD).mpr (by linarith)
      simp only [DICutoff.schwartzPhi_apply, DICutoff.phi_eq_zero_left hr,
        Complex.ofReal_zero, mul_zero]
    · have hceil : 5 * D ≤ (⌈5 * D⌉₊ : ℝ) := Nat.le_ceil _
      have hnhi : (⌈5 * D⌉₊ : ℝ) < n := by exact_mod_cast lt_of_not_ge hhi
      have hr : 5 ≤ (n : ℝ) / D := (le_div_iff₀ hD).mpr (by linarith)
      simp only [DICutoff.schwartzPhi_apply, DICutoff.phi_eq_zero_right hr,
        Complex.ofReal_zero, mul_zero]

theorem typeISecondPrincipalMellinRow_finite_square (f : ArithmeticFunction ℂ) (d : ℕ) (c : ℕ+)
    (hd : 0 < d) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ) (hR : ∀ r ∈ R, 0 < r)
    (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) (u : ℕ) (Ns : Finset ℕ) (χ : ℕ → ℂ) :
    (∑ n ∈ Ns, χ n * (typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A (u * n) *
        star (typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A (u * n)))) =
      ∑ v ∈ typeISecondNativeModuli d R H F α β,
        ∑ w ∈ typeISecondNativeFrequencies A R H F α β,
          typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v w *
            ∑ n ∈ Ns, typeIFirstNativeKernel c (u * n) v w * χ n := by
  classical
  simp_rw [typeISecondPrincipalMellinRow_square_nat f d c hd R₀ H₀ ξ R H hR F α β A u,
    typeISecondNativeKernel_nat, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  apply sum_congr rfl
  intro n hn
  ring

def typeISecondCutoffSquareSource (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ)
    (g : 𝓢(ℝ, ℂ)) (D C : ℝ) (u : ℕ+) (Cs : Finset ℕ+) : ℂ :=
  ∑ c ∈ Cs, g ((c : ℝ) / C) * ∑ n ∈ Icc 0 ⌈5 * D⌉₊,
    DICutoff.schwartzPhi DICutoff.order ((n : ℝ) / D) *
      (typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A ((u : ℕ) * n) *
        star (typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A ((u : ℕ) * n)))

theorem typeISecondCutoffSquareSource_eq (f : ArithmeticFunction ℂ) (d : ℕ) (hd : 0 < d)
    (R₀ H₀ ξ : ℝ) (R H : Finset ℕ) (hR : ∀ r ∈ R, 0 < r)
    (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ)
    (g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (C : ℝ) (u : ℕ+) (Cs : Finset ℕ+) :
    typeISecondCutoffSquareSource f d R₀ H₀ ξ R H F α β A g D C u Cs =
      typeISecondSource (DICutoff.schwartzPhi DICutoff.order) g D C u
        (typeISecondNativeModuli d R H F α β) (typeISecondNativeFrequencies A R H F α β) Cs
        (typeISecondNativeB f d R₀ H₀ ξ R H F α β A) := by
  classical
  unfold typeISecondCutoffSquareSource typeISecondSource typeISecondNativeB
  simp_rw [typeISecondPrincipalMellinRow_finite_square f d _ hd R₀ H₀ ξ R H hR F α β A u,
    typeISecondCellCount_eq_unmasked, typeISecondNativeKernel_cutoff_finite_nat hD, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro n hn
  ring

theorem typeISecondCutoffSquareSource_poisson (f : ArithmeticFunction ℂ) (d : ℕ) (hd : 0 < d)
    (R₀ H₀ ξ : ℝ) (R H : Finset ℕ) (hR : ∀ r ∈ R, 0 < r)
    (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ)
    (g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (C : ℝ) (u : ℕ+) (Cs : Finset ℕ+) :
    typeISecondCutoffSquareSource f d R₀ H₀ ξ R H F α β A g D C u Cs =
      ∑' h : ℤ, ∑ v ∈ typeISecondNativeModuli d R H F α β,
        ∑ w ∈ typeISecondNativeFrequencies A R H F α β,
          typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v w *
            ∑ c ∈ Cs, typeISecondMixedFrequency (DICutoff.schwartzPhi DICutoff.order) g D C u v c w h := by
  rw [typeISecondCutoffSquareSource_eq f d hd R₀ H₀ ξ R H hR F α β A g hD,
    typeISecondSource_mixed_poisson _ g hD]
  rfl

end

end Erdos287.PairPrimeMoment
