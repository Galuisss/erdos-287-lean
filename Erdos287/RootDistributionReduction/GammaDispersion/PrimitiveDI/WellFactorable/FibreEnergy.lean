import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.Costs.FactorFibres

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def finiteFrequencyFibre {ι : Type*} (S : Finset ι) (f : ι → ℤ) (w : ℤ) : Finset ι :=
  S.filter (fun i ↦ f i = w)

def finiteFrequencyCollisions {ι : Type*} (S : Finset ι) (f : ι → ℤ) : Finset (ι × ι) :=
  (S ×ˢ S).filter (fun p ↦ f p.1 = f p.2)

def finiteFrequencyCoefficient {ι : Type*} (S : Finset ι) (f : ι → ℤ) (F : ι → ℂ) (w : ℤ) : ℂ :=
  ∑ i ∈ finiteFrequencyFibre S f w, F i

theorem finiteFrequencyFibre_card_sq_sum_le {ι : Type*} (S : Finset ι) (f : ι → ℤ) (W : Finset ℤ) :
    (∑ w ∈ W, (finiteFrequencyFibre S f w).card ^ 2) ≤ (finiteFrequencyCollisions S f).card := by
  let C := (finiteFrequencyCollisions S f).filter (fun p ↦ f p.1 ∈ W)
  have hmap : ∀ p ∈ C, f p.1 ∈ W := fun p hp ↦ (mem_filter.mp hp).2
  have hc := card_eq_sum_card_fiberwise (s := C) (t := W) (f := fun p : ι × ι ↦ f p.1) hmap
  have he (w : ℤ) (hw : w ∈ W) :
      C.filter (fun p : ι × ι ↦ f p.1 = w) = finiteFrequencyFibre S f w ×ˢ finiteFrequencyFibre S f w := by
    ext p
    simp only [C, finiteFrequencyCollisions, finiteFrequencyFibre, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨⟨hp, hq⟩, hpq⟩, hpW⟩, hpw⟩
      exact ⟨⟨hp, hpw⟩, hq, hpq.symm.trans hpw⟩
    · rintro ⟨⟨hp, hpw⟩, hq, hqw⟩
      exact ⟨⟨⟨⟨hp, hq⟩, hpw.trans hqw.symm⟩, hpw.symm ▸ hw⟩, hpw⟩
  have hsum : (∑ w ∈ W, (finiteFrequencyFibre S f w).card ^ 2) = C.card := by
    rw [hc]
    apply sum_congr rfl
    intro w hw
    rw [he w hw, card_product, pow_two]
  rw [hsum]
  exact card_filter_le _ _

theorem finiteFrequencyCoefficient_energy_le {ι : Type*} (S : Finset ι) (f : ι → ℤ)
    (F : ι → ℂ) (W : Finset ℤ) (R : ℝ) (hF : ∀ i ∈ S, ‖F i‖ ≤ R) :
    (∑ w ∈ W, ‖finiteFrequencyCoefficient S f F w‖ ^ 2) ≤
      R ^ 2 * ((finiteFrequencyCollisions S f).card : ℝ) := by
  have hpoint (w : ℤ) :
      ‖finiteFrequencyCoefficient S f F w‖ ^ 2 ≤ ((finiteFrequencyFibre S f w).card : ℝ) ^ 2 * R ^ 2 := by
    apply (norm_sum_sq_le_card_energy (finiteFrequencyFibre S f w) F).trans
    calc
      _ ≤ ((finiteFrequencyFibre S f w).card : ℝ) * ∑ _i ∈ finiteFrequencyFibre S f w, R ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact sum_le_sum (fun i hi ↦ pow_le_pow_left₀ (norm_nonneg _) (hF i (mem_filter.mp hi).1) 2)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
  calc
    _ ≤ ∑ w ∈ W, ((finiteFrequencyFibre S f w).card : ℝ) ^ 2 * R ^ 2 := sum_le_sum (fun w hw ↦ hpoint w)
    _ = R ^ 2 * ∑ w ∈ W, ((finiteFrequencyFibre S f w).card : ℝ) ^ 2 := by rw [← sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by exact_mod_cast finiteFrequencyFibre_card_sq_sum_le S f W) (sq_nonneg _)

end

end Erdos287.PairPrimeMoment
