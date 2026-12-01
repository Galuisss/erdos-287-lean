import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Cutoff

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

 theorem finite_nonnegative_gram_norm {ι : Type*} (E : Finset ι) (w : ι → ℝ) (z : ι → ℂ)
    (hw : ∀ i ∈ E, 0 ≤ w i) :
    ‖∑ i ∈ E, (w i : ℂ) * (z i * star (z i))‖ = ∑ i ∈ E, w i * ‖z i‖ ^ 2 := by
  have hs (x : ℂ) : x * star x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.star_def, Complex.ofReal_pow] using Complex.mul_conj' x
  have he : (∑ i ∈ E, (w i : ℂ) * (z i * star (z i))) =
      ((∑ i ∈ E, w i * ‖z i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    apply sum_congr rfl
    intro i hi
    rw [hs, Complex.ofReal_pow]
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)

 theorem finite_nonnegative_square_completion {ι : Type*} (E S : Finset ι) (hSE : S ⊆ E)
    (w : ι → ℝ) (z : ι → ℂ) (hw : ∀ i ∈ E, 0 ≤ w i) (h1 : ∀ i ∈ S, w i = 1) :
    (∑ i ∈ S, ‖z i‖ ^ 2) ≤ ‖∑ i ∈ E, (w i : ℂ) * (z i * star (z i))‖ := by
  rw [finite_nonnegative_gram_norm E w z hw]
  calc
    _ = ∑ i ∈ S, w i * ‖z i‖ ^ 2 := by
      apply sum_congr rfl
      intro i hi
      rw [h1 i hi, one_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSE (fun i hi _ ↦ mul_nonneg (hw i hi) (sq_nonneg _))

 theorem typeISecondCutoffSquareSource_majorant (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ ξ : ℝ) (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ)
    {D C : ℝ} (hD : 0 < D) (hC : 0 < C) (u : ℕ+)
    (Cs Cbox : Finset ℕ+) (Ns : Finset ℕ) (hCs : Cbox ⊆ Cs)
    (hCb : ∀ c ∈ Cbox, C ≤ c ∧ (c : ℝ) ≤ 2 * C)
    (hNb : ∀ n ∈ Ns, D ≤ n ∧ (n : ℝ) ≤ 2 * D) :
    (∑ c ∈ Cbox, ∑ n ∈ Ns,
      ‖typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A ((u : ℕ) * n)‖ ^ 2) ≤
      ‖typeISecondCutoffSquareSource f d R₀ H₀ ξ R H F α β A
        (DICutoff.schwartzPhi DICutoff.order) D C u Cs‖ := by
  classical
  have hNs : Ns ⊆ Icc 0 ⌈5 * D⌉₊ := by
    intro n hn
    refine mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
    have hle : (n : ℝ) ≤ (⌈5 * D⌉₊ : ℝ) := (hNb n hn).2.trans
      ((by linarith only [hD] : 2 * D ≤ 5 * D).trans (Nat.le_ceil _))
    exact_mod_cast hle
  have hh := finite_nonnegative_square_completion (Cs ×ˢ Icc 0 ⌈5 * D⌉₊) (Cbox ×ˢ Ns)
    (product_subset_product hCs hNs)
    (fun p ↦ DICutoff.phi DICutoff.order ((p.1 : ℝ) / C) * DICutoff.phi DICutoff.order ((p.2 : ℝ) / D))
    (fun p ↦ typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β p.1 A ((u : ℕ) * p.2))
    (fun p hp ↦ mul_nonneg (DICutoff.phi_bounds _ _).1 (DICutoff.phi_bounds _ _).1) (by
      intro p hp
      have hc := hCb p.1 (mem_product.mp hp).1
      have hn := hNb p.2 (mem_product.mp hp).2
      rw [DICutoff.phi_eq_one ⟨(le_div_iff₀ hC).mpr (by linarith only [hc.1]),
        (div_le_iff₀ hC).mpr (by linarith only [hc.2, hC])⟩,
        DICutoff.phi_eq_one ⟨(le_div_iff₀ hD).mpr (by linarith only [hn.1]),
          (div_le_iff₀ hD).mpr (by linarith only [hn.2, hD])⟩, one_mul])
  simpa only [sum_product, typeISecondCutoffSquareSource, DICutoff.schwartzPhi_apply,
    Complex.ofReal_mul, mul_sum, mul_assoc] using hh

end

end Erdos287.PairPrimeMoment
