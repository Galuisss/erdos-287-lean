import Erdos287.Poisson
import Erdos287.Kloosterman

/-! Actual smooth reciprocal sums and their full Kloosterman Poisson expansion. -/

namespace Erdos287.DIPoisson

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

variable {q : ℕ} [NeZero q]

theorem kloosterman_norm_le_modulus (a b : ZMod q) : ‖Kloosterman.sum q a b‖ ≤ q := by
  have hc : Fintype.card ((ZMod q)ˣ) ≤ q := by
    simpa only [ZMod.card] using
      Fintype.card_le_of_injective (fun u : (ZMod q)ˣ => (u : ZMod q)) Units.val_injective
  calc
    _ ≤ ∑ u : (ZMod q)ˣ, ‖ZMod.stdAddChar (a * (u : ZMod q) + b * (↑u⁻¹ : ZMod q))‖ :=
      norm_sum_le _ _
    _ = Fintype.card ((ZMod q)ˣ) := by simp only [Kloosterman.stdAddChar_norm, sum_const,
      card_univ, nsmul_eq_mul, mul_one]
    _ ≤ _ := by exact_mod_cast hc

theorem fourier_residue (h : ℤ) (a : ZMod q) :
    fourier h ((a.val : ℝ) / (q : ℝ) : UnitAddCircle) =
      ZMod.stdAddChar ((h : ZMod q) * a) := by
  have heq : ((h * (a.val : ℤ) : ℤ) : ZMod q) = (h : ZMod q) * a := by simp
  rw [← heq, ZMod.stdAddChar_coe, fourier_coe_apply]
  push_cast
  congr 1
  ring

theorem labelPhase_reciprocal (b h : ℤ) :
    Poisson.labelPhase q univ (Kloosterman.reciprocalPhase q b) h =
      Kloosterman.sum q (h : ZMod q) (b : ZMod q) := by
  rw [Kloosterman.sum_intCast]
  simp only [Poisson.labelPhase, Kloosterman.completeKloosterman, fourier_residue]
  apply sum_congr rfl
  intro a ha
  exact mul_comm _ _

def reciprocalCount (f : 𝓢(ℝ, ℂ)) (q : ℕ) [NeZero q] (b : ℤ) : ℂ :=
  ∑' d : ℤ, Kloosterman.reciprocalPhase q b (d : ZMod q) * f d

theorem reciprocalCount_eq_labelCount (f : 𝓢(ℝ, ℂ)) (b : ℤ) :
    reciprocalCount f q b = Poisson.labelCount f q univ (Kloosterman.reciprocalPhase q b) := by
  simp only [reciprocalCount, Poisson.labelCount, mem_univ, ite_true]

theorem reciprocalCount_poisson (f : 𝓢(ℝ, ℂ)) (b : ℤ) :
    reciprocalCount f q b = (q : ℝ)⁻¹ • ∑' h : ℤ,
      (𝓕 f) ((h : ℝ) / (q : ℝ)) * Kloosterman.sum q (h : ZMod q) (b : ZMod q) := by
  rw [reciprocalCount_eq_labelCount, Poisson.labelCount_poisson f (NeZero.pos q)]
  simp_rw [labelPhase_reciprocal]

theorem summable_norm_reciprocalCount (f : 𝓢(ℝ, ℂ)) (b : ℤ) :
    Summable (fun d : ℤ => ‖Kloosterman.reciprocalPhase q b (d : ZMod q) * f d‖) := by
  simpa only [mem_univ, ite_true] using Poisson.summable_norm_labelCount f (NeZero.pos q)
    univ (Kloosterman.reciprocalPhase q b)

theorem summable_norm_kloostermanFrequency (f : 𝓢(ℝ, ℂ)) (b : ℤ) :
    Summable (fun h : ℤ => ‖(𝓕 f) ((h : ℝ) / (q : ℝ)) *
      Kloosterman.sum q (h : ZMod q) (b : ZMod q)‖) := by
  simpa only [labelPhase_reciprocal] using Poisson.summable_norm_labelFrequency f (NeZero.pos q)
    univ (Kloosterman.reciprocalPhase q b)

def nonzeroFrequency (f : 𝓢(ℝ, ℂ)) (q : ℕ) [NeZero q] (b h : ℤ) : ℂ :=
  if h = 0 then 0 else (𝓕 f) ((h : ℝ) / (q : ℝ)) *
    Kloosterman.sum q (h : ZMod q) (b : ZMod q)

theorem reciprocalCount_sub_zero (f : 𝓢(ℝ, ℂ)) (b : ℤ) :
    reciprocalCount f q b - (q : ℝ)⁻¹ •
      ((∫ x : ℝ, f x) * Kloosterman.sum q 0 (b : ZMod q)) =
      (q : ℝ)⁻¹ • ∑' h : ℤ, nonzeroFrequency f q b h := by
  have hzero : (∑ a : ZMod q, Kloosterman.reciprocalPhase q b a) =
      Kloosterman.sum q 0 (b : ZMod q) := by
    simpa only [Poisson.labelPhase_zero, Int.cast_zero] using labelPhase_reciprocal (q := q) b 0
  rw [reciprocalCount_eq_labelCount, ← hzero,
    Poisson.labelCount_sub_main f (NeZero.pos q)]
  congr 1
  apply tsum_congr
  intro h
  simp only [Poisson.labelRemainder, nonzeroFrequency, labelPhase_reciprocal]

theorem rescaled_reciprocal_poisson (f : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (b : ZMod q) :
    (∑' d : ℤ, if IsUnit (d : ZMod q) then
      ZMod.stdAddChar (b * (d : ZMod q)⁻¹) * f ((d : ℝ) / D) else 0) =
      (D / (q : ℝ)) • ∑' h : ℤ, (𝓕 f) ((D / (q : ℝ)) * h) *
        Kloosterman.sum q (h : ZMod q) b := by
  have h := reciprocalCount_poisson (q := q) (Poisson.rescale f D hD.ne') (b.val : ℤ)
  simp only [reciprocalCount, Kloosterman.reciprocalPhase, Int.cast_natCast,
    ZMod.natCast_zmod_val, Poisson.rescale_apply, ite_mul, zero_mul,
    Poisson.fourier_rescale f hD, smul_mul_assoc, tsum_const_smul'', smul_smul] at h
  have heq : (q : ℝ)⁻¹ * D = D / q := by ring
  rw [heq] at h
  convert h using 1
  congr 1
  apply tsum_congr
  intro h
  congr 2
  ring

theorem rescaled_inverse_poisson (f : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D)
    (u : (ZMod q)ˣ) (n : ℤ) :
    (∑' d : ℤ, if IsUnit (d : ZMod q) then
      ZMod.stdAddChar ((n : ZMod q) * (↑u⁻¹ : ZMod q) * (d : ZMod q)⁻¹) *
        f ((d : ℝ) / D) else 0) =
      (D / (q : ℝ)) • ∑' h : ℤ, (𝓕 f) ((D / (q : ℝ)) * h) *
        Kloosterman.sum q (h : ZMod q) ((n : ZMod q) * (↑u⁻¹ : ZMod q)) :=
  rescaled_reciprocal_poisson f hD _

theorem summable_norm_rescaled_frequency (f : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (b : ZMod q) :
    Summable (fun h : ℤ => ‖(𝓕 f) ((D / (q : ℝ)) * h) *
      Kloosterman.sum q (h : ZMod q) b‖) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hs : Summable (fun h : ℤ => ‖(𝓕 f) ((D / (q : ℝ)) * h)‖) := by
    simpa only [zero_add] using Poisson.summable_norm_affine (𝓕 f) 0 (D / (q : ℝ))
      (div_pos hD hq).ne'
  apply (hs.mul_right (q : ℝ)).of_nonneg_of_le (fun h => norm_nonneg _) (fun h => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (kloosterman_norm_le_modulus _ _) (norm_nonneg _)

end

end Erdos287.DIPoisson
