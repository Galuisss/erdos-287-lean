import Erdos287.ClassicalDI.SharedShort.UnitZero.ScaleStrong
import Erdos287.ClassicalDI.SharedShort.HB.Assembly.Decay
import Erdos287.ClassicalDI.SharedShort.HB.Assembly.Normalize

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- The original HB row consumes its complete nonzero first-Cauchy energy. -/
theorem actualWFRow_window_subexp_of_energy_M0 {n k : ℕ}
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
    (x : ℝ) (hxN : N ≤ x) (hx : x ≤ 100 * A.modulus * N)
    (hMV : M * V ≤ x)
    (henergy : (∑ s ∈ C, ‖squarefreeArithmeticFactor g s‖ ^ 2) *
      (∑ u ∈ U, ‖(hbBoxLeft HU j box selection u : ℂ)‖ ^ 2) *
      ‖∑ s ∈ C, ∑' h : ℤ, if h = 0 then 0 else
        actualPairCarrierUnitFrequency (A := A) (e := e) (S := Aux) (T := WF) (short := s)
          P hN (coprimeWFFactor f s) DICutoff.order r hM w L R
          (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn HU j a box selection) h‖ ≤
      4 * x ^ 2 * Real.exp (2 * (Real.log N) ^ (1 / 1000 : ℝ)) *
        (x ^ (-(τ / 4)) + 10 * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16))) :
    ‖actualWFRow A e N hN P f g C U WF (Icc 1 ⌊2 * V⌋₊)
      (fun u => (hbBoxLeft HU j box selection u : ℂ))
      (fun u => smoothProductWindowCoefficient r w L R u (hbRawShortColumn HU j a box selection))‖ ≤
      x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 40) := by
  have hz := UnitZero.actualWFRow_window_norm_marked_strong_M0 A e hD hN P f g J hJ hf hg
    Aux WF C S Amax Rmax hS hC hAux hWF hSN hAN hRN hSV
    HU j a B box selection hk eHB hmax hVlower hVupper hprod hbox hVN hB hj hj4 hfactor
    U hU hM hMN hBN r hw L R hAuxP Y hY x hxN hx
  have hV : 0 ≤ V := (Real.exp_pos _).le.trans hVlower
  have hF : (1 : ℝ) ≤ Dispersion.zeroModeFixedModulus A (e (.inl 0)) := by
    exact_mod_cast Dispersion.zeroModeFixedModulus_pos A (e (.inl 0))
  have hFsqrt : 1 ≤ Real.sqrt (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hF
  have hzero : M * V / Real.sqrt (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) *
      Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) ≤
      x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) :=
    mul_le_mul_of_nonneg_right ((div_le_self (mul_nonneg hM.le hV) hFsqrt).trans hMV)
      (Real.exp_nonneg _)
  exact first_cauchy_norm_decay_M0 hN hxN
    (hz.trans (add_le_add hzero (Real.sqrt_le_sqrt henergy)))

end
end Erdos287.ClassicalDI.SharedShort.HB
