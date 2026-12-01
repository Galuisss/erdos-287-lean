import Erdos287.ClassicalDI.Dispersion.GammaFactored.FamilyTransport
import Erdos287.ClassicalDI.Dispersion.GammaStretchedBounds
import Erdos287.ClassicalDI.TypeI.Outer.Production

namespace Erdos287.ClassicalDI.Dispersion
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment Erdos287.FactorableUpper
open GammaFactored
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  rosserFamilyCoefficient codeModulus
set_option linter.constructorNameAsVariable false

theorem gammaDyadicUnitHBBox_typeI_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (L R t : ℕ) (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 40 * N) (htt : t ≤ A.primeForm (e (.inl 0)) R)
    (u : RosserFourierIndex N) (mainBlock auxBlock block : ℕ)
    (hprimeBlock : block ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t))
    (hregion : Block (dyadicLabelExponent (Erdos287.FactorableUpper.dyadicUpper block) auxBlock)
      (dyadicLabelExponent (Erdos287.FactorableUpper.dyadicUpper block) mainBlock))
    (j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hactive : box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block j)
    (hI : hbBoxTypeI (gammaDyadicSigma auxBlock mainBlock block) block j box) :
    ‖gammaDyadicUnitHBBox A e N hN (actualRhoFamilyWeight A e N hN L R u)
      (gammaDyadicSigma auxBlock mainBlock block) auxBlock mainBlock block j box
        (A.primeForm (e (.inl 0)) L) t‖ ≤
      (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ^ (1 - τ / 4) +
        N ^ (1 - typeISmoothingExponent / 8) := by
  classical
  let x : ℝ := Erdos287.FactorableUpper.dyadicUpper block
  let θ := dyadicLabelExponent x auxBlock
  let ξ := dyadicLabelExponent x mainBlock
  let s := σ θ ξ - 3 * θ - τ
  let B := ⌊N ^ (3 / 5 : ℝ)⌋₊
  let Prime := Ioc (A.primeForm (e (.inl 0)) L) t
  have hx := primeDyadicUpper_bounds_M0 A e hD hN hNL hRN htt hprimeBlock
  have hs := typeI_split_exponent hregion
  let f := actualGammaSplit A e N hN L R u x s hx.1 hx.2 hs.1 hs.2
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hB : (B : ℝ) ≤ N ^ (3 / 5 : ℝ) := Nat.floor_le (Real.rpow_nonneg hN0.le _)
  have hB3 : (B : ℝ) ≤ N ^ (3 : ℕ) := hB.trans (by
    rw [← Real.rpow_natCast N 3]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hBB3 : ((B * B : ℕ) : ℝ) ≤ N ^ (3 : ℕ) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ N ^ (3 / 5 : ℝ) * N ^ (3 / 5 : ℝ) := mul_le_mul hB hB (Nat.cast_nonneg _) (by positivity)
      _ = N ^ (6 / 5 : ℝ) := by rw [← Real.rpow_add hN0]; congr 1; norm_num
      _ ≤ _ := by rw [← Real.rpow_natCast N 3]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  obtain ⟨a, ha, hne⟩ := (mem_filter.mp hactive).2
  have ha0 : 0 < a := by have := (mem_Ioc.mp (mem_filter.mp ha).1).1; omega
  have ht0 : 0 < t := ha0.trans_le (mem_Ioc.mp (mem_filter.mp ha).1).2
  have hsup0 : 0 < Prime.sup id := ha0.trans_le (le_sup (f := id) (mem_filter.mp ha).1)
  have hsupT : Prime.sup id ≤ t := Finset.sup_le (fun a ha => (mem_Ioc.mp ha).2)
  have htN : (t : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
    (show (t : ℝ) ≤ A.primeForm (e (.inl 0)) R by exact_mod_cast htt).trans
      (primeForm_endpoint_bounds A hD hN _ hRN)
  have hbound := TypeI.actualTypeI_coprimeHBBox_bound_M0 A e hD hN hx.1
    (by convert hx.2 using 1 <;> norm_num [DITail.omega]) auxBlock mainBlock hregion
    (actualRhoFamilyWeight A e N hN L R u) f B B B hB3 hB3 hBB3 (by simp only [pow_two, le_rfl]) hB
    Prime block j hj hj4 box hsup0 ((by exact_mod_cast hsupT : ((Prime.sup id : ℕ) : ℝ) ≤ t).trans htN)
    (mem_filter.mp hactive).1 hactive hI rfl (A.primeForm (e (.inl 0)) L) t
    ((Nat.zero_le L).trans_lt (primeForm_gt_variable A _ _)) ht0 hprimeBlock htN
  have hx0 := hN0.trans_le hx.1
  have heq : x * x ^ (-(τ / 4)) = x ^ (1 - τ / 4) := by
    rw [mul_comm, ← Real.rpow_add_one hx0.ne']
    congr 1
    ring
  rw [gammaDyadicUnitHBBox_eq_splitHBBox A e N hN _ f]
  simpa only [x, gammaDyadicSigma, TypeI.actualTypeIPairCarrier, gammaDyadicPairCarrier, heq] using hbound

end
end Erdos287.ClassicalDI.Dispersion
