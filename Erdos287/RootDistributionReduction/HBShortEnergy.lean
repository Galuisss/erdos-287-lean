import Erdos287.RootDistributionReduction.ShortFourierEnergy
import Erdos287.RootDistributionReduction.HBLongUniform
import Erdos287.RootDistributionReduction.PoissonCarrierBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26

theorem hb_short_l1_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {B T₀ : ℕ} (hB : 0 < B)
    (hT₀N : (T₀ : ℝ) ≤ 10 * N) (hBT : B ≤ A.primeForm (e (.inl 0)) T₀)
    (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (a q : ℕ) [NeZero q]
    (hVN : (2 : ℝ) ^ (a + 1) ≤ N) (m : ZMod q) :
    (∑ v ∈ Ico (2 ^ a) (2 ^ (a + 1)), ‖(dyadicArithmeticFactor (hbBoxRight U j box selection) a v : ℂ) *
      ZMod.stdAddChar (m * (v : ZMod q))‖) ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  let V := Ico (2 ^ a) (2 ^ (a + 1))
  have hV (v : ℕ) (hv : v ∈ V) : 0 < v ∧ (v : ℝ) ≤ N :=
    ⟨(Nat.two_pow_pos a).trans_le (mem_Ico.mp hv).1,
      (show (v : ℝ) ≤ (2 : ℝ) ^ (a + 1) by exact_mod_cast (mem_Ico.mp hv).2.le).trans hVN⟩
  have hn (v : ℕ) (hv : v ∈ V) : ‖(dyadicArithmeticFactor (hbBoxRight U j box selection) a v : ℂ) *
      ZMod.stdAddChar (m * (v : ZMod q))‖ ≤ N ^ (2 / (10 : ℝ) ^ 18) := by
    rw [norm_mul, Kloosterman.stdAddChar_norm, mul_one]
    exact hb_left_coefficient_uniform_M26 A hD hN _ hB hT₀N hBT U j hj hj4 box hbox selectionᶜ a v (hV v hv).1
      ((hV v hv).2.trans (le_self_pow₀ hN1 (by norm_num : (3 : ℕ) ≠ 0)))
  have hc : (V.card : ℝ) ≤ N := positive_nat_finset_card_le V hN0.le hV
  calc
    _ ≤ ∑ _v ∈ V, N ^ (2 / (10 : ℝ) ^ 18) := sum_le_sum hn
    _ = (V.card : ℝ) * N ^ (2 / (10 : ℝ) ^ 18) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N * N ^ (2 / (10 : ℝ) ^ 18) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by nth_rw 1 [← Real.rpow_one N]; exact (Real.rpow_add hN0 _ _).symm

/-- Parseval pays the actual short HB convolution and every moving-window twist. -/
theorem hb_shortFourier_energy_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {B T₀ : ℕ} (hB : 0 < B)
    (hT₀N : (T₀ : ℝ) ≤ 10 * N) (hBT : B ≤ A.primeForm (e (.inl 0)) T₀)
    (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (a Q q : ℕ) [NeZero Q] [NeZero q]
    (hVN : (2 : ℝ) ^ (a + 1) ≤ N) (hVQ : (2 : ℝ) ^ (a + 1) ≤ Q) (m : ZMod q) :
    let V := Ico (2 ^ a) (2 ^ (a + 1))
    let β := fun v ↦ (dyadicArithmeticFactor (hbBoxRight U j box selection) a v : ℂ) * ZMod.stdAddChar (m * (v : ZMod q))
    (∑ ξ : ZMod Q, ‖shortFourierCoefficient V β Q ξ‖ ^ 2) ≤
      (Q : ℝ) * (2 : ℝ) ^ a * N ^ (4 / (10 : ℝ) ^ 18) := by
  dsimp only
  let V := Ico (2 ^ a) (2 ^ (a + 1))
  let β := fun v ↦ (dyadicArithmeticFactor (hbBoxRight U j box selection) a v : ℂ) * ZMod.stdAddChar (m * (v : ZMod q))
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hV (v : ℕ) (hv : v ∈ V) : 0 < v ∧ (v : ℝ) ≤ N ∧ v < Q := by
    have hh := mem_Ico.mp hv
    refine ⟨(Nat.two_pow_pos a).trans_le hh.1, ?_, ?_⟩
    · exact (show (v : ℝ) ≤ (2 : ℝ) ^ (a + 1) by exact_mod_cast hh.2.le).trans hVN
    · exact_mod_cast ((show (v : ℝ) < (2 : ℝ) ^ (a + 1) by exact_mod_cast hh.2).trans_le hVQ)
  have hnorm (v : ℕ) (hv : v ∈ V) : ‖β v‖ ≤ N ^ (2 / (10 : ℝ) ^ 18) := by
    rw [show β v = (dyadicArithmeticFactor (hbBoxRight U j box selection) a v : ℂ) * ZMod.stdAddChar (m * (v : ZMod q)) from rfl,
      norm_mul, Kloosterman.stdAddChar_norm, mul_one]
    exact hb_left_coefficient_uniform_M26 A hD hN _ hB hT₀N hBT U j hj hj4 box hbox selectionᶜ a v (hV v hv).1
      ((hV v hv).2.1.trans (le_self_pow₀ hN1 (by norm_num : (3 : ℕ) ≠ 0)))
  have hcard : (V.card : ℝ) = (2 : ℝ) ^ a := by
    have hn : (2 : ℕ) ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
    simp only [V, Nat.card_Ico, hn]
    rw [show 2 * 2 ^ a - 2 ^ a = (2 : ℕ) ^ a by omega]
    push_cast
    rfl
  rw [shortFourierCoefficient_parseval_of_lt V β Q (fun v hv ↦ (hV v hv).2.2)]
  calc
    _ ≤ (Q : ℝ) * ∑ _v ∈ V, (N ^ (2 / (10 : ℝ) ^ 18)) ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun v hv ↦ pow_le_pow_left₀ (norm_nonneg _) (hnorm v hv) 2) (Nat.cast_nonneg _)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, hcard, ← Real.rpow_mul_natCast hN0.le]
      rw [show (2 / (10 : ℝ) ^ 18) * (2 : ℕ) = 4 / (10 : ℝ) ^ 18 by norm_num]
      ring

end

end Erdos287.PairPrimeMoment
