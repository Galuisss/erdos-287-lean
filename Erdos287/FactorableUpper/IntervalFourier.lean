import Erdos287.Kloosterman.Completion

/-! Exact finite Fourier detection of the ordered-prime and support intervals. -/

namespace Erdos287.FactorableUpper

noncomputable section

open Finset

variable {q : ℕ} [NeZero q]

def intervalCount (q : ℕ) [NeZero q] (A : ℤ) (L : ℕ) (x : ZMod q) : ℂ :=
  ∑ j ∈ range L, if x = (A : ZMod q) + (j : ZMod q) then 1 else 0

def intervalCoefficient (q : ℕ) [NeZero q] (A : ℤ) (L : ℕ) (m : ZMod q) : ℂ :=
  (q : ℂ)⁻¹ * Kloosterman.intervalFourier q A L (-m)

theorem dft_intervalCount (A : ℤ) (L : ℕ) (m : ZMod q) :
    ZMod.dft (intervalCount q A L) m = Kloosterman.intervalFourier q A L (-m) := by
  simp only [ZMod.dft_apply, intervalCount, smul_eq_mul, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_ite_eq']
  simp only [mem_univ, ite_true]
  congr 1
  ring

theorem intervalCount_fourier (A : ℤ) (L : ℕ) (x : ZMod q) :
    intervalCount q A L x =
      ∑ m : ZMod q, intervalCoefficient q A L m * ZMod.stdAddChar (m * x) := by
  have h := congrFun (ZMod.dft.symm_apply_apply (intervalCount q A L)) x
  have hf : intervalCount q A L x = (q : ℂ)⁻¹ * ∑ m : ZMod q,
      ZMod.stdAddChar (m * x) * Kloosterman.intervalFourier q A L (-m) := by
    simpa only [ZMod.invDFT_apply, smul_eq_mul, dft_intervalCount] using h.symm
  rw [hf, mul_sum]
  apply sum_congr rfl
  intro m hm
  unfold intervalCoefficient
  ring

theorem intervalCoefficient_l1 (A : ℤ) {L : ℕ} (hL : L ≤ q) :
    (∑ m : ZMod q, ‖intervalCoefficient q A L m‖) ≤ 3 + 2 * Real.log q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hneg : (∑ m : ZMod q, ‖Kloosterman.intervalFourier q A L (-m)‖) =
      ∑ m : ZMod q, ‖Kloosterman.intervalFourier q A L m‖ := by
    exact Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ (fun m => by simp)
  simp only [intervalCoefficient, norm_mul, norm_inv, Complex.norm_natCast]
  rw [← mul_sum, hneg]
  calc
    _ ≤ (q : ℝ)⁻¹ * ((q : ℝ) * (3 + 2 * Real.log q)) :=
      mul_le_mul_of_nonneg_left (Kloosterman.intervalFourier_lone A L hL) (by positivity)
    _ = _ := by field_simp

theorem intervalCount_norm_le_one (A : ℤ) {L : ℕ} (hL : L ≤ q) (x : ZMod q) :
    ‖intervalCount q A L x‖ ≤ 1 := by
  let S : Finset ℕ := (range L).filter (fun j : ℕ => x = (A : ZMod q) + (j : ZMod q))
  have hc : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hiL, hix⟩ := mem_filter.mp hi
    obtain ⟨hjL, hjx⟩ := mem_filter.mp hj
    have hij : (i : ZMod q) = (j : ZMod q) := add_left_cancel (hix.symm.trans hjx)
    have hiq : i < q := (mem_range.mp hiL).trans_le hL
    have hjq : j < q := (mem_range.mp hjL).trans_le hL
    have hval := congrArg ZMod.val hij
    simpa only [ZMod.val_natCast_of_lt hiq, ZMod.val_natCast_of_lt hjq] using hval
  have heq : intervalCount q A L x = (S.card : ℂ) := by
    simp only [intervalCount, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [heq, Complex.norm_natCast]
  exact_mod_cast hc

end

end Erdos287.FactorableUpper
