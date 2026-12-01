import Erdos287.ClassicalDI.SharedShort.WFRow
import Erdos287.ClassicalDI.SharedShort.UnitZero.Energy
import Erdos287.ClassicalDI.SharedShort.UnitZero.Scale

namespace Erdos287.ClassicalDI.SharedShort.UnitZero
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- The full original row splits into the complete physical zero term and all nonzero frequencies. -/
theorem actualWFRow_window_cauchy_zero_nonzero {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (P : Finset (ℕ × ℕ)) (f g : ArithmeticFunction ℂ) (C U T V : Finset ℕ)
    (alpha beta : ℕ → ℂ) (r Y : ℕ) {M : ℝ} (hM : 0 < M) (hY : 5 * M ≤ (Y : ℝ))
    (w L R : ℝ) (hU : ∀ u ∈ U, 1 ≤ (u : ℝ) / M ∧ (u : ℝ) / M ≤ 4) :
    ‖actualWFRow A e N hN P f g C U T V alpha
      (fun u => smoothProductWindowCoefficient r w L R u beta)‖ ^ 2 ≤
      (∑ s ∈ C, ‖squarefreeArithmeticFactor g s‖ ^ 2) * (∑ u ∈ U, ‖alpha u‖ ^ 2) *
        (∑ s ∈ C, ‖actualPairCarrierUnitZero (A := A) (e := e)
          (S := P.image Prod.snd) (T := T) (short := s) P hN (coprimeWFFactor f s)
          DICutoff.order r M w L R V beta‖) +
      (∑ s ∈ C, ‖squarefreeArithmeticFactor g s‖ ^ 2) * (∑ u ∈ U, ‖alpha u‖ ^ 2) *
        ‖∑ s ∈ C, ∑' h : ℤ, if h = 0 then 0 else
          actualPairCarrierUnitFrequency (A := A) (e := e) (S := P.image Prod.snd)
            (T := T) (short := s) P hN (coprimeWFFactor f s)
            DICutoff.order r hM w L R V beta h‖ := by
  apply (actualWFRow_window_cauchy A e N hN P f g C U T V alpha beta r Y hM hY w L R hU).trans
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let Z := fun s => actualPairCarrierUnitZero (A := A) (e := e)
    (S := P.image Prod.snd) (T := T) (short := s) P hN (coprimeWFFactor f s)
    DICutoff.order r M w L R V beta
  let Q := fun s => ∑' h : ℤ, if h = 0 then 0 else
    actualPairCarrierUnitFrequency (A := A) (e := e) (S := P.image Prod.snd)
      (T := T) (short := s) P hN (coprimeWFFactor f s)
      DICutoff.order r hM w L R V beta h
  calc
    _ = (∑ s ∈ C, Z s).re + (∑ s ∈ C, Q s).re := by
      simp only [Complex.re_sum]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro s hs
      dsimp only [Z, Q]
      rw [actualPairCarrierUnitCutoff_zero_nonzero P hN (coprimeWFFactor f s)
        DICutoff.order r Y hM hY w L R V beta, Complex.add_re]
    _ ≤ ‖∑ s ∈ C, Z s‖ + ‖∑ s ∈ C, Q s‖ :=
      add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)
    _ ≤ _ := add_le_add (norm_sum_le _ _) le_rfl

/-- The original row with its complete physical zero branch paid internally. -/
theorem actualWFRow_window_zero_paid_M0 {n k : ℕ}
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
    (hAuxP : Aux = P.image Prod.snd) (Y : ℕ) (hY : 5 * M ≤ (Y : ℝ)) :
    ‖actualWFRow A e N hN P f g C U WF (Icc 1 ⌊2 * V⌋₊) (fun u => (hbBoxLeft HU j box selection u : ℂ))
      (fun u => smoothProductWindowCoefficient r w L R u (hbRawShortColumn HU j a box selection))‖ ^ 2 ≤
      (M * V) ^ 2 / (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) *
        Real.exp (-Real.sqrt (Real.log N) / 16) +
      (∑ s ∈ C, ‖squarefreeArithmeticFactor g s‖ ^ 2) *
        (∑ u ∈ U, ‖(hbBoxLeft HU j box selection u : ℂ)‖ ^ 2) *
        ‖∑ s ∈ C, ∑' h : ℤ, if h = 0 then 0 else
          actualPairCarrierUnitFrequency (A := A) (e := e) (S := Aux) (T := WF) (short := s)
            P hN (coprimeWFFactor f s) DICutoff.order r hM w L R
            (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn HU j a box selection) h‖ := by
  subst Aux
  have hUw (u : ℕ) (hu : u ∈ U) : 1 ≤ (u : ℝ) / M ∧ (u : ℝ) / M ≤ 4 := by
    exact ⟨(le_div_iff₀ hM).mpr (by simpa only [one_mul] using (hU u hu).1),
      (div_le_iff₀ hM).mpr (by simpa only [mul_comm] using (hU u hu).2)⟩
  have hc := actualWFRow_window_cauchy_zero_nonzero A e N hN P f g C U WF
    (Icc 1 ⌊2 * V⌋₊) (fun u => (hbBoxLeft HU j box selection u : ℂ))
    (hbRawShortColumn HU j a box selection) r Y hM hY w L R hUw
  have he := actualWFRow_zero_energy_M0 A e hD hN P f g J hJ hf hg
    (P.image Prod.snd) WF C S Amax Rmax hS hC hAux hWF hSN hAN hRN hSV
    HU j a B box selection hk eHB hmax hVlower hVupper hprod hbox hVN hB hj hj4 hfactor
    U (fun u hu => ⟨by exact_mod_cast hM.trans_le (hU u hu).1, (hU u hu).2⟩) hM.le hMN hBN
    DICutoff.order r hw L R
  exact hc.trans (add_le_add he le_rfl)

/-- Numerical passage from the two nonnegative first-Cauchy branches to the row norm. -/
theorem norm_le_of_sq_le_add {z : ℂ} {B H : ℝ} (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hz : ‖z‖ ^ 2 ≤ B ^ 2 + H) : ‖z‖ ≤ B + Real.sqrt H := by
  nlinarith only [hz, norm_nonneg z, hB, Real.sqrt_nonneg H, Real.sq_sqrt hH,
    mul_nonneg hB (Real.sqrt_nonneg H)]

/-- The actual row after paying the complete zero branch and taking the first-Cauchy square root. -/
theorem actualWFRow_window_norm_M0 {n k : ℕ}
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
    (hAuxP : Aux = P.image Prod.snd) (Y : ℕ) (hY : 5 * M ≤ (Y : ℝ)) :
    ‖actualWFRow A e N hN P f g C U WF (Icc 1 ⌊2 * V⌋₊) (fun u => (hbBoxLeft HU j box selection u : ℂ))
      (fun u => smoothProductWindowCoefficient r w L R u (hbRawShortColumn HU j a box selection))‖ ≤
      M * V / Real.sqrt (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) *
        Real.exp (-Real.sqrt (Real.log N) / 32) +
      Real.sqrt ((∑ s ∈ C, ‖squarefreeArithmeticFactor g s‖ ^ 2) *
        (∑ u ∈ U, ‖(hbBoxLeft HU j box selection u : ℂ)‖ ^ 2) *
        ‖∑ s ∈ C, ∑' h : ℤ, if h = 0 then 0 else
          actualPairCarrierUnitFrequency (A := A) (e := e) (S := Aux) (T := WF) (short := s)
            P hN (coprimeWFFactor f s) DICutoff.order r hM w L R
            (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn HU j a box selection) h‖) := by
  have hc := actualWFRow_window_zero_paid_M0 A e hD hN P f g J hJ hf hg
    Aux WF C S Amax Rmax hS hC hAux hWF hSN hAN hRN hSV
    HU j a B box selection hk eHB hmax hVlower hVupper hprod hbox hVN hB hj hj4 hfactor
    U hU hM hMN hBN r hw L R hAuxP Y hY
  have hV : 0 ≤ V := (Real.exp_pos _).le.trans hVlower
  have hF : (0 : ℝ) < Dispersion.zeroModeFixedModulus A (e (.inl 0)) := by
    exact_mod_cast Dispersion.zeroModeFixedModulus_pos A (e (.inl 0))
  apply norm_le_of_sq_le_add (by positivity) (by positivity)
  convert hc using 1
  have he : Real.exp (-Real.sqrt (Real.log N) / 16) =
      (Real.exp (-Real.sqrt (Real.log N) / 32)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp only [he, mul_pow, div_pow, Real.sq_sqrt hF.le]

end
end Erdos287.ClassicalDI.SharedShort.UnitZero
