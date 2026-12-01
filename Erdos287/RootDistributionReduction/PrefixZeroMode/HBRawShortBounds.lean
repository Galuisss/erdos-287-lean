import Erdos287.RootDistributionReduction.PrefixZeroMode.HBRawCoprimeFibre

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Erdos287.RatioAverage
open scoped Classical

theorem hbRawShortColumn_divisor_envelope {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {v V : ℝ} (hv : 6 ≤ v)
    (hVupper : V ≤ Real.exp (v / 3)) (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (n : ℕ) (hn : 0 < n) :
    ‖hbRawShortColumn U j a box selection n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8 := by
  obtain ⟨kind, cap, hcap, heq⟩ := hbBoxRight_roughBox U j box selection e
  let B := roughBoxOfData kind (fun i ↦ 2 ^ box (e i).val) cap
  let T : ℝ := (2 : ℝ) ^ box (e 0).val
  have hT1 : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hprod1 : 1 ≤ ∏ i : Fin k, (2 : ℝ) ^ box (e i.succ).val := one_le_prod₀ fun _ _ ↦ one_le_pow₀ (by norm_num)
  have hTV : T ≤ 2 * V := by
    apply (le_mul_of_one_le_right (zero_le_one.trans hT1) hprod1).trans
    simpa only [T, Fin.prod_univ_succ] using hprod
  have hTex : 2 * T ≤ Real.exp v := (by linarith only [hTV] : 2 * T ≤ 4 * V).trans
    (four_mul_support_le_exp hv hVupper)
  have hlogs (i : Fin (k + 1)) : Real.log (cap i : ℝ) ≤ v := by
    by_cases hc0 : cap i = 0
    · simpa only [hc0, Nat.cast_zero, Real.log_zero] using (by linarith only [hv] : 0 ≤ v)
    · have hcp : 0 < (cap i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc0
      have hci : (cap i : ℝ) ≤ (2 : ℝ) ^ (box (e i).val + 1) := by
        exact_mod_cast (hcap i).trans (Nat.sub_le _ 1)
      have hpow : (2 : ℝ) ^ box (e i).val ≤ T := pow_le_pow_right₀ (by norm_num) (hmax i)
      have hcT : (cap i : ℝ) ≤ 2 * T := by rw [pow_succ] at hci; nlinarith only [hci, hpow]
      simpa only [Real.log_exp] using Real.log_le_log hcp (hcT.trans hTex)
  have hB := B.norm_coefficient_le (w := 0) hk (by linarith only [hv] : 0 ≤ v)
    (show 1 ≤ B.frontLower by exact Nat.one_le_two_pow)
    (fun i ↦ show 1 ≤ B.tailLower i from Nat.one_le_two_pow) (hlogs 0) (fun i ↦ hlogs i.succ) 1 n n hn
  have hvalue : (hbBoxRight U j box selection n : ℂ) = B.coefficient 0 1 n n := by
    simpa only [roughArithmetic_zero, show 1 ≤ n by omega, le_refl, and_self, ite_true] using heq 0 1 n n
  have hfull : ‖(hbBoxRight U j box selection n : ℂ)‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8 := by
    rw [hvalue]
    exact hB
  change ‖((if n ∈ Ico (2 ^ a) (2 ^ (a + 1)) then hbBoxRight U j box selection n else 0 : ℝ) : ℂ)‖ ≤ _
  split_ifs
  · exact hfull
  · simp only [Complex.ofReal_zero, norm_zero]; positivity

/-- The original HB coefficient fills both columns of the complete moving-window
small-gcd zero mode, with no extra coefficient or character-sum input. -/
theorem hbBoxRight_raw_self_small_gcd_fibre_phi_bound {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {v V : ℝ}
    (hv : 1000000000000000000000000 ≤ v)
    (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val)
    (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (A B R J r rPhi : ℕ) (hA : 0 < A) (hB : 0 < B)
    {w₁ w₂ longScale : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hscale : 0 ≤ longScale)
    (L₁ R₁ L₂ R₂ : ℝ) (ρ : ∀ t : ℕ, (ZMod (Nat.gcd (A * t) B))ˣ) :
    (∑ t ∈ (Icc 1 R).filter (fun t ↦ Nat.gcd (A * t) B ≤ H),
      (t.divisors.card : ℝ) ^ J / (Nat.lcm (A * t) B : ℝ) *
        ‖∫ x : ℝ, (DICutoff.phi rPhi x : ℂ) * ratioError (Icc 1 ⌊2 * V⌋₊) (Icc 1 ⌊2 * V⌋₊)
          (coprimeCoefficient (A * t) (smoothProductWindowCoefficient r w₁ L₁ R₁ (longScale * x)
            (hbRawShortColumn U j a box selection)))
          (coprimeCoefficient B (smoothProductWindowCoefficient r w₂ L₂ R₂ (longScale * x)
            (hbRawShortColumn U j a box selection))) (Nat.gcd (A * t) B) (ρ t)‖) ≤
      45 * ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ (2 * J + 3) *
        (1 + Real.log R) ^ (2 ^ (J + 1)) * (V ^ 2 * Real.exp (-Real.sqrt v / 2)) := by
  exact hbBoxRight_raw_coprime_small_gcd_fibre_phi_bound hk U j a box selection e hmax
    (hbRawShortColumn U j a box selection) hv hVlower hVupper hprod hbox H hH
    (fun n hn ↦ hbRawShortColumn_divisor_envelope hk U j a box selection e hmax
      (by linarith only [hv]) hVupper hprod n (mem_Icc.mp hn).1)
    A B R J r hA hB hw₁ hw₂ L₁ R₁ L₂ R₂ rPhi hscale ρ

end

end Erdos287.PairPrimeMoment
