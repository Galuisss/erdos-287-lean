import Erdos287.RootDistributionReduction.DoubleCompletion

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem star_stdAddChar (q : ℕ) [NeZero q] (z : ZMod q) :
    star (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  rw [Complex.star_def, ← Complex.inv_eq_conj (Kloosterman.stdAddChar_norm z), AddChar.map_neg_eq_inv]

theorem dft_bilinear_pairing (q : ℕ) [NeZero q] (f g : ZMod q → ℂ) :
    (∑ m, ZMod.dft f m * g m) = ∑ x, f x * ZMod.dft g x := by
  simp only [ZMod.dft_apply, smul_eq_mul, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro m hm
  rw [mul_comm m x]
  ring

theorem dft_star (q : ℕ) [NeZero q] (f : ZMod q → ℂ) (m : ZMod q) :
    ZMod.dft (fun x ↦ star (f x)) m = star (ZMod.dft f (-m)) := by
  simp only [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul, star_stdAddChar, mul_neg, neg_neg]
  apply sum_congr rfl
  intro x hx
  ring

theorem dft_parseval (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    (∑ m, ‖ZMod.dft f m‖ ^ 2) = (q : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  have he (x : ZMod q) : ZMod.dft (fun m ↦ star (ZMod.dft f m)) x = (q : ℂ) * star (f x) := by
    rw [dft_star]
    have hh := congrFun (ZMod.dft_dft f) (-x)
    rw [hh]
    simp only [neg_neg, smul_eq_mul, star_mul, star_natCast]
    ring
  have hp := dft_bilinear_pairing q f (fun m ↦ star (ZMod.dft f m))
  simp only [he] at hp
  have hr : (∑ m, ZMod.dft f m * star (ZMod.dft f m)) =
      (q : ℂ) * ∑ x, f x * star (f x) := by
    rw [hp, mul_sum]
    apply sum_congr rfl
    intro x hx
    ring
  simp only [Complex.star_def, Complex.mul_conj'] at hr
  exact_mod_cast hr

/-- Parseval for the literal short coefficients, including all residue collisions. -/
theorem shortFourierCoefficient_parseval (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) [NeZero q] :
    (∑ m : ZMod q, ‖shortFourierCoefficient V β q m‖ ^ 2) =
      (q : ℝ) * ∑ x : ZMod q, ‖shortResidueProfile V β q x‖ ^ 2 := by
  simpa only [dft_shortResidueProfile] using dft_parseval q (shortResidueProfile V β q)

theorem shortResidueProfile_energy_of_injective (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) [NeZero q]
    (hinj : Set.InjOn (fun v : ℕ ↦ (v : ZMod q)) V) :
    (∑ x : ZMod q, ‖shortResidueProfile V β q x‖ ^ 2) = ∑ v ∈ V, ‖β v‖ ^ 2 := by
  classical
  have he : (∑ x : ZMod q, ‖shortResidueProfile V β q x‖ ^ 2) =
      ∑ x ∈ V.image (fun v : ℕ ↦ (v : ZMod q)), ‖shortResidueProfile V β q x‖ ^ 2 := by
    symm
    apply sum_subset (subset_univ _)
    intro x hx hn
    have hz : shortResidueProfile V β q x = 0 := by
      unfold shortResidueProfile
      apply sum_eq_zero
      intro v hv
      exact ite_eq_right (fun h ↦ hn (mem_image.mpr ⟨v, hv, h.symm⟩))
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [he, sum_image hinj]
  apply sum_congr rfl
  intro v hv
  have hp : shortResidueProfile V β q (v : ZMod q) = β v := by
    unfold shortResidueProfile
    rw [sum_eq_single v]
    · exact ite_eq_left rfl
    · intro u hu hne
      exact ite_eq_right (fun he ↦ hne (hinj hu hv he.symm))
    · exact fun h ↦ (h hv).elim
  rw [hp]

theorem shortFourierCoefficient_parseval_of_lt (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) [NeZero q]
    (hV : ∀ v ∈ V, v < q) :
    (∑ m : ZMod q, ‖shortFourierCoefficient V β q m‖ ^ 2) = (q : ℝ) * ∑ v ∈ V, ‖β v‖ ^ 2 := by
  rw [shortFourierCoefficient_parseval, shortResidueProfile_energy_of_injective]
  intro v hv w hw he
  exact ((ZMod.natCast_eq_natCast_iff v w q).mp he).eq_of_lt_of_lt (hV v hv) (hV w hw)

theorem shortFourierCoefficient_l1_sq_le (V : Finset ℕ) (β : ℕ → ℂ) (q : ℕ) [NeZero q]
    (hV : ∀ v ∈ V, v < q) :
    (∑ m : ZMod q, ‖shortFourierCoefficient V β q m‖) ^ 2 ≤ (q : ℝ) ^ 2 * ∑ v ∈ V, ‖β v‖ ^ 2 := by
  have hcs := sum_mul_sq_le_sq_mul_sq (s := (univ : Finset (ZMod q)))
    (fun _ ↦ (1 : ℝ)) (fun m ↦ ‖shortFourierCoefficient V β q m‖)
  simp only [one_mul, one_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one,
    shortFourierCoefficient_parseval_of_lt V β q hV] at hcs
  exact hcs.trans_eq (by ring)

end

end Erdos287.PairPrimeMoment
