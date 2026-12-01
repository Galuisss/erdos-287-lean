import Erdos287.ClassicalDI.SharedShort.UnitZero.Marked

namespace Erdos287.ClassicalDI.SharedShort.UnitZero
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- The genuine square-root logarithmic decay leaves the marked c=16 margin. -/
theorem zero_sqrt_decay_strong {v y : ℝ} (hv : 16 ≤ v) (hy : 0 ≤ y) (hyv : y ≤ 2 * v) :
    Real.exp (-Real.sqrt v / 32) ≤ Real.exp (-(y ^ (1 / 16 : ℝ)) / 16) := by
  have hv0 : 0 ≤ v := by linarith only [hv]
  have hv1 : 1 ≤ v := by linarith only [hv]
  have hy2 : y ≤ v ^ (2 : ℕ) := by nlinarith only [hyv, hv]
  have hp : y ^ (1 / 16 : ℝ) ≤ v ^ (1 / 8 : ℝ) := by
    apply (Real.rpow_le_rpow hy hy2 (by norm_num : (0 : ℝ) ≤ 1 / 16)).trans_eq
    rw [← Real.rpow_natCast_mul hv0]
    norm_num
  have hq : (2 : ℝ) ≤ v ^ (1 / 4 : ℝ) := by
    have hh := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2 ^ 4)
      (show (2 : ℝ) ^ 4 ≤ v by linarith only [hv]) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have he : ((2 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 2 := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    simpa only [he] using hh
  have hs : (v ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt v := by
    rw [← Real.rpow_mul_natCast hv0, Real.sqrt_eq_rpow]
    congr 1
    norm_num
  have hquarter := Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)
  have hm := mul_nonneg (sub_nonneg.mpr hq) (Real.rpow_nonneg hv0 (1 / 4 : ℝ))
  rw [sub_mul, ← pow_two, hs] at hm
  exact Real.exp_le_exp.mpr (by linarith only [hp, hquarter, hm])

theorem zero_sqrt_decay_marked_strong_M0 {N x : ℝ} (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hxN : N ≤ x)
    (hx : x ≤ 100 * A.modulus * N) :
    Real.exp (-Real.sqrt (Real.log N) / 32) ≤
      Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) := by
  apply zero_sqrt_decay_strong _
    (Real.log_nonneg ((Deletion.Generic.one_lt_of_M26_quarter_le hN).le.trans hxN))
    (marked_scale_log_le_two A hD hN hxN hx)
  have hh := Deletion.Generic.log_ge_one_e24_of_quarter hN
  linarith only [hh]

theorem actualWFRow_window_norm_marked_strong_M0 {n k : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N V M : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (f g : ArithmeticFunction ℂ) (J : ℕ) (hJ : J ≤ sieveDimension)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ J)
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ J)
    (Aux WF C : Finset ℕ) (S Amax Rmax : ℕ) (hS : 0 < S)
    (hC : C ⊆ Ico S (2 * S))
    (hAux : ∀ a ∈ Aux, a ≤ Amax) (hWF : ∀ r ∈ WF, r ≤ Rmax)
    (hSN : ((2 * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (hAN : (Amax : ℝ) ≤ N ^ (3 : ℕ))
    (hRN : (Rmax : ℝ) ≤ N ^ (3 : ℕ))
    (hSV : (S : ℝ) ≤ V * N ^ (-(1 / 20000000000 : ℝ)))
    (HU j a B : ℕ) (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length)) (hk : k ≤ 7)
    (eHB : Fin (k + 1) ≃ ↥(selectionᶜ)) (hmax : ∀ i, box (eHB i).val ≤ box (eHB 0).val)
    (hVlower : Real.exp (Real.log N / 15) ≤ V) (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (eHB i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (eHB i).val)
    (hVN : 2 * V ≤ N ^ (3 : ℕ))
    (hB : 0 < B) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (hfactor : box ∈ factorBoxVectors (HeathBrown.factors HU j).length B)
    (U : Finset ℕ) (hU : ∀ u ∈ U, M ≤ (u : ℝ) ∧ (u : ℝ) ≤ 4 * M)
    (hM : 0 < M) (hMN : 4 * M ≤ N ^ (3 : ℕ))
    (hBN : ((2 * B : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (r : ℕ) {w : ℝ} (hw : 0 < w) (L R : ℝ)
    (hAuxP : Aux = P.image Prod.snd) (Y : ℕ) (hY : 5 * M ≤ (Y : ℝ))
    (x : ℝ) (hxN : N ≤ x) (hx : x ≤ 100 * A.modulus * N) :
    ‖actualWFRow A e N hN P f g C U WF (Icc 1 ⌊2 * V⌋₊) (fun u => (hbBoxLeft HU j box selection u : ℂ))
      (fun u => smoothProductWindowCoefficient r w L R u (hbRawShortColumn HU j a box selection))‖ ≤
      M * V / Real.sqrt (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) *
        Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) +
      Real.sqrt ((∑ s ∈ C, ‖squarefreeArithmeticFactor g s‖ ^ 2) *
        (∑ u ∈ U, ‖(hbBoxLeft HU j box selection u : ℂ)‖ ^ 2) *
        ‖∑ s ∈ C, ∑' h : ℤ, if h = 0 then 0 else
          actualPairCarrierUnitFrequency (A := A) (e := e) (S := Aux) (T := WF) (short := s)
            P hN (coprimeWFFactor f s) DICutoff.order r hM w L R
            (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn HU j a box selection) h‖) := by
  have hn := actualWFRow_window_norm_M0 A e hD hN P f g J hJ hf hg
    Aux WF C S Amax Rmax hS hC hAux hWF hSN hAN hRN hSV
    HU j a B box selection hk eHB hmax hVlower hVupper hprod hbox hVN hB hj hj4 hfactor
    U hU hM hMN hBN r hw L R hAuxP Y hY
  have hV : 0 ≤ V := (Real.exp_pos _).le.trans hVlower
  apply hn.trans
  exact add_le_add (mul_le_mul_of_nonneg_left
    (zero_sqrt_decay_marked_strong_M0 A hD hN hxN hx) (by positivity)) le_rfl

end
end Erdos287.ClassicalDI.SharedShort.UnitZero
