import Erdos287.ClassicalDI.FirstPoisson.Poisson
import Erdos287.ClassicalDI.FirstPoisson.Payment

namespace Erdos287.ClassicalDI.FirstPoisson

noncomputable section
open Finset
open Erdos287.PairPrimeMoment

attribute [local irreducible] ClassicalDI.M0

theorem firstRootFamily_count_very_low_height {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    {M x : ℝ} (hM : 0 < M)
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (q : ℕ) [NeZero q] (c : ι → ℕ) (hc : ∀ a ∈ S, (c a).Coprime q)
    (V : Finset ℕ) (β : ℕ → ℂ)
    (hheight : (q : ℝ) / M ≤ x ^ (-(1 / 100 : ℝ))) :
    ‖(∑ a ∈ S, C a * unitSingleCutoffCount M q (c a) V β) -
      ∑ a ∈ S, C a * unitSingleRootFrequency M q (c a) V β 0‖ ≤
      M * (∑ a ∈ S, ‖C a‖) * (∑ v ∈ V, ‖β v‖) * x ^ (-9 : ℝ) := by
  rw [firstRootFamily_poisson S C hM q c hc V β]
  exact firstRootFamily_very_low_height S C hM hx q c V β hheight

theorem firstRootFamily_count_truncation {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    {M x : ℝ} (hM : 0 < M)
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (q : ℕ) [NeZero q] (c : ι → ℕ) (hc : ∀ a ∈ S, (c a).Coprime q)
    (V : Finset ℕ) (β : ℕ → ℂ)
    (hheight : (q : ℝ) / M ≤ x ^ (-(1 / 100 : ℝ)))
    (H : ℕ) (hH : 0 < H) :
    ‖((∑ a ∈ S, C a * unitSingleCutoffCount M q (c a) V β) -
        ∑ a ∈ S, C a * unitSingleRootFrequency M q (c a) V β 0) -
      ∑ a ∈ S, C a * ∑ h ∈ DIPoisson.finiteFrequencies H, nonzeroFrequency M q (c a) V β h‖ ≤
      M * (∑ a ∈ S, ‖C a‖) * (∑ v ∈ V, ‖β v‖) * (x ^ (-9 : ℝ) / H) := by
  rw [firstRootFamily_poisson S C hM q c hc V β]
  exact firstRootFamily_truncation_very_low_height S C hM hx q c V β hheight H hH

theorem firstRootFamily_rounded_truncation {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    {M x H : ℝ} (hM : 0 < M)
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (q : ℕ) [NeZero q] (c : ι → ℕ) (V : Finset ℕ) (β : ℕ → ℂ)
    (hheight : (q : ℝ) / M ≤ x ^ (-(1 / 100 : ℝ))) (hH : 2 ≤ H) :
    ‖(∑ a ∈ S, C a * ∑' h : ℤ, nonzeroFrequency M q (c a) V β h) -
      ∑ a ∈ S, C a * ∑ h ∈ DIPoisson.finiteFrequencies ⌊H⌋₊, nonzeroFrequency M q (c a) V β h‖ ≤
      M * (∑ a ∈ S, ‖C a‖) * (∑ v ∈ V, ‖β v‖) * (2 * x ^ (-9 : ℝ) / H) := by
  have hfloor : 1 ≤ ⌊H⌋₊ := (Nat.one_le_floor_iff H).mpr (by linarith)
  have hfloorR : (0 : ℝ) < ⌊H⌋₊ := by exact_mod_cast (show 0 < ⌊H⌋₊ by omega)
  have hhalf : H / 2 ≤ (⌊H⌋₊ : ℝ) := by have := Nat.lt_floor_add_one H; linarith
  apply (firstRootFamily_truncation_very_low_height S C hM hx q c V β hheight ⌊H⌋₊ (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (div_le_div_iff₀ hfloorR (by linarith : 0 < H)).mpr
  have hh := mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg
    (Threshold.pos_of_quarter_le hx).le (-9 : ℝ))
  nlinarith only [hh]

end
end Erdos287.ClassicalDI.FirstPoisson
