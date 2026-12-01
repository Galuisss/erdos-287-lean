import Erdos287.RootDistributionReduction.FiniteMeanEnergy
import Mathlib.Algebra.Group.Units.Equiv

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem finite_add_group_surjective_sum {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    (φ : G →+ H) (hφ : Function.Surjective φ) (F : H → ℂ) :
    (Fintype.card H : ℂ) * ∑ g : G, F (φ g) =
      (Fintype.card G : ℂ) * ∑ h : H, F h := by
  classical
  have hleft (g : G) : (∑ h : H, F (φ g + h)) = ∑ h : H, F h :=
    Equiv.sum_comp (Equiv.addLeft (φ g)) F
  have hright (h : H) : (∑ g : G, F (φ g + h)) = ∑ g : G, F (φ g) := by
    obtain ⟨g₀, rfl⟩ := hφ h
    simpa only [Equiv.coe_addRight, map_add] using
      Equiv.sum_comp (Equiv.addRight g₀) (fun g : G ↦ F (φ g))
  calc
    _ = ∑ h : H, ∑ g : G, F (φ g + h) := by
      simp only [hright, sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ g : G, ∑ h : H, F (φ g + h) := sum_comm
    _ = _ := by simp only [hleft, sum_const, card_univ, nsmul_eq_mul]

theorem finite_add_group_surjective_mean {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    (φ : G →+ H) (hφ : Function.Surjective φ) (F : H → ℂ) :
    (Fintype.card G : ℂ)⁻¹ * ∑ g : G, F (φ g) =
      (Fintype.card H : ℂ)⁻¹ * ∑ h : H, F h := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hH : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := finite_add_group_surjective_sum φ hφ F
  have hh : (∑ g : G, F (φ g)) / (Fintype.card G : ℂ) =
      (∑ h : H, F h) / (Fintype.card H : ℂ) :=
    (div_eq_div_iff hG hH).mpr (by simpa only [mul_comm] using h)
  simpa only [div_eq_mul_inv, mul_comm] using hh

theorem finite_add_group_surjective_zero_mean {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    (φ : G →+ H) (hφ : Function.Surjective φ) (F : H → ℂ) (hF : (∑ h : H, F h) = 0) :
    (∑ g : G, F (φ g)) = 0 := by
  have hH : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := finite_add_group_surjective_sum φ hφ F
  rw [hF, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hH

end

end Erdos287.PairPrimeMoment
