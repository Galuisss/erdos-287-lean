import Erdos287.RootDistributionReduction.MovingWindowFourier
import Erdos287.RootDistributionReduction.HBFactorBoxes
import Erdos287.RootDistributionReduction.RegularBudgets

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

def hbWindowLower (L block : ℕ) : ℕ := max L (2 ^ block - 1)
def hbWindowUpper (T block : ℕ) : ℕ := min T (2 ^ (block + 1) - 1)

theorem mem_hbWindow_iff (L T block m : ℕ) :
    m ∈ dyadicSlice (Ioc L T) block ↔ hbWindowLower L block < m ∧ m ≤ hbWindowUpper T block := by
  have hp : 0 < 2 ^ block := Nat.two_pow_pos _
  have hp' : 0 < 2 ^ (block + 1) := Nat.two_pow_pos _
  constructor
  · intro hm
    have hmem := mem_Ioc.mp (mem_filter.mp hm).1
    have hm0 : m ≠ 0 := by omega
    have hh := (Nat.log_eq_iff (Or.inr ⟨by omega, hm0⟩)).mp (mem_filter.mp hm).2
    unfold hbWindowLower hbWindowUpper
    omega
  · intro hm
    have hm0 : m ≠ 0 := by unfold hbWindowLower at hm; omega
    have hpow : 2 ^ block ≤ m ∧ m < 2 ^ (block + 1) := by
      unfold hbWindowLower hbWindowUpper at hm
      omega
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ?_, ?_⟩
    · unfold hbWindowLower hbWindowUpper at hm
      omega
    · exact (Nat.log_eq_iff (Or.inr ⟨by omega, hm0⟩)).mpr hpow

theorem hbWindow_nonempty_bounds {L T block m : ℕ} (hm : m ∈ dyadicSlice (Ioc L T) block) :
    hbWindowLower L block ≤ hbWindowUpper T block := by
  have hh := (mem_hbWindow_iff L T block m).mp hm
  omega

theorem hb_moving_product_row_fourier {q : ℕ} [NeZero q] (V : Finset ℕ)
    (U j : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (a L T block u : ℕ)
    (C : ℕ → ℕ → ℂ) (hu : 0 < u)
    (hwindow : hbWindowLower L block ≤ hbWindowUpper T block) (hT : T < q) (hV : ∀ v ∈ V, v < q) :
    let β := fun v ↦ (dyadicArithmeticFactor (hbBoxRight U j box selection) a v : ℂ)
    (∑ v ∈ V, if u * v ∈ dyadicSlice (Ioc L T) block then β v * C u v else 0) =
      ∑ m : ZMod q, productWindowCoefficient q (hbWindowLower L block) (hbWindowUpper T block) u m *
        ∑ v ∈ V, (β v * ZMod.stdAddChar (m * (v : ZMod q))) * C u v := by
  classical
  dsimp only
  simp only [mem_hbWindow_iff]
  exact moving_product_row_fourier V _ C hwindow hu ((min_le_left _ _).trans_lt hT) hV

theorem hb_moving_product_row_sq_le {q : ℕ} [NeZero q] (V : Finset ℕ)
    (U j : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (a L T block u : ℕ)
    (C : ℕ → ℕ → ℂ) (hu : 0 < u)
    (hwindow : hbWindowLower L block ≤ hbWindowUpper T block) (hT : T < q) (hV : ∀ v ∈ V, v < q) :
    let β := fun v ↦ (dyadicArithmeticFactor (hbBoxRight U j box selection) a v : ℂ)
    ‖∑ v ∈ V, if u * v ∈ dyadicSlice (Ioc L T) block then β v * C u v else 0‖ ^ 2 ≤
      (3 + 2 * Real.log q) * ∑ m : ZMod q, intervalFrequencyEnvelope q (-m) *
        ‖∑ v ∈ V, (β v * ZMod.stdAddChar (m * (v : ZMod q))) * C u v‖ ^ 2 := by
  dsimp only
  simp only [mem_hbWindow_iff]
  exact moving_product_row_sq_le V _ C hwindow hu ((min_le_left _ _).trans_lt hT) hV

attribute [local irreducible] sieveDimension M26

theorem moving_window_log_budget_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (i : Fin sieveDimension) {T q : ℕ} (hq : 0 < q) (hTN : (T : ℝ) ≤ 10 * N)
    (hqT : q ≤ 2 * A.primeForm i T) :
    (3 + 2 * Real.log q) ^ 2 ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hB0 : 0 < A.primeForm i T := by
    exact Nat.zero_le T |>.trans_lt (primeForm_gt_variable A i T)
  have hlog := hb_log_box_factor_M26 A hD hN i hB0 hTN (le_refl (A.primeForm i T))
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqbound : (q : ℝ) ≤ 2 * (A.primeForm i T : ℝ) := by exact_mod_cast hqT
  have hlogq := Real.log_le_log hqR hqbound
  have hlogN : 1 ≤ Real.log N := (by norm_num : (1 : ℝ) ≤ 10 ^ 60).trans (log_scale_lower_M26 hN)
  have hnonneg : 0 ≤ 3 + 2 * Real.log q := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hlogq0 := Real.log_nonneg hq1
    linarith only [hlogq0]
  calc
    _ ≤ (100 * Real.log N) ^ 2 := pow_le_pow_left₀ hnonneg (by linarith only [hlog, hlogq, hlogN]) 2
    _ ≤ _ := regular_polylog_budget_M26 hN (by norm_num : 2 ≤ 10 ^ 20)

end

end Erdos287.PairPrimeMoment
