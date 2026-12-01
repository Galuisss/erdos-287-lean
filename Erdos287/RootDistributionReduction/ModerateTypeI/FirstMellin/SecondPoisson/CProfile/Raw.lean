import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Integral
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.ComplexInverse
import Erdos287.MaassPoincare.KloostermanReality

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage DIMellin DoubleHeight
open scoped SchwartzMap FourierTransform

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] DICutoff.order

theorem typeISecond_sum_subtype_eq {ι : Type*} (T : Finset ι) (F : T → ℂ) (G : ι → ℂ)
    (h : ∀ x, F x = G x.val) : (∑ x : T, F x) = ∑ x ∈ T, G x := by
  classical
  refine sum_bij (fun x _ ↦ x.val) (fun x _ ↦ x.property) ?_ ?_ ?_
  · intro x hx y hy he
    exact Subtype.ext he
  · intro x hx
    exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
  · intro x hx
    exact h x

theorem typeISecond_kloosterman_comm {q : ℕ} [NeZero q] (a b : ZMod q) :
    Kloosterman.sum q a b = Kloosterman.sum q b a := by
  letI : DecidableEq (ZMod q) := ZMod.decidableEq q
  unfold Kloosterman.sum
  apply Fintype.sum_equiv (Equiv.inv ((ZMod q)ˣ))
  intro t
  change ZMod.stdAddChar (a * (t : ZMod q) + b * (↑t⁻¹ : ZMod q)) =
    ZMod.stdAddChar (b * (↑t⁻¹ : ZMod q) + a * (↑((t⁻¹)⁻¹) : ZMod q))
  rw [inv_inv]
  congr 1
  ring

theorem typeISecond_mixedKloosterman_comm {u v : ℕ} (q : MixedModulus u v) (m n : ℤ) :
    mixedKloostermanSum q m n = mixedKloostermanSum q n m := by
  let z := ZMod.unitOfIsCoprime (u : ℤ) q.property.2
  unfold mixedKloostermanSum
  simp only [kloostermanSum_eq_project, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  change Kloosterman.sum (v * q.val) (n : ZMod (v * q.val))
      ((m : ZMod (v * q.val)) * (↑z⁻¹ : ZMod (v * q.val))) =
    Kloosterman.sum (v * q.val) (m : ZMod (v * q.val))
      ((n : ZMod (v * q.val)) * (↑z⁻¹ : ZMod (v * q.val)))
  rw [typeISecond_kloosterman_comm, Kloosterman.sum_mul_unit]

abbrev TypeISecondCIndex (U V P Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) :=
  (q : coprimeDyadicPairs U V) × (m : frequencyWindow P) × (n : frequencyWindow Q) ×
    ↥(mixedPhysicalModuli (n := (n : ℤ)) (m := (m : ℤ)) (coprimePair_left_pos q) (coprimePair_right_pos q)
      (by exact_mod_cast (frequencyWindow_pos n.property).ne')
      (by exact_mod_cast (frequencyWindow_pos m.property).ne')
      (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le (typeISecondCSource_window_one hY))))

def typeISecondCIndexArgument {U V P Q Y : ℝ} {hY : 100 * Real.exp 6 ≤ Y}
    (p : TypeISecondCIndex U V P Q Y hY) : ℝ :=
  typeISecondPhysicalArgument p.1.val.val.1 p.1.val.val.2 p.2.2.2.val.val p.2.1 p.2.2.1

def typeISecondCIndexPoint {U V P Q Y : ℝ} (C D : ℝ) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (p : TypeISecondCIndex U V P Q Y hY) (ξ : ℂ) : ℂ :=
  (geometricMellinPhase (-ξ.re) ((p.1.val.val.2 : ℝ) / V) *
    geometricMellinPhase (ξ.im - ξ.re)
      (typeISecondCPhaseScale Y P Q C p.1.val.val.1 p.1.val.val.2)) *
      geometricMellinPhase ((ξ.re + ξ.im) / 2) ((p.2.1 : ℝ) / P) *
      geometricMellinPhase ((ξ.im - ξ.re) / 2) ((p.2.2.1 : ℝ) / Q) *
        (typeISecondCSourceTest (signedSourceFrequency negative P (2 * V * C / D)) Y hY ξ.re ξ.im).physical
          (typeISecondCIndexArgument p)

def typeISecondCIndexCoefficient {U V P Q Y : ℝ} (D : ℝ) (hY : 100 * Real.exp 6 ≤ Y)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (p : TypeISecondCIndex U V P Q Y hY) : ℂ :=
  B p.1 p.2.2.1 * ((D / ((p.1.val.val.2 : ℝ) * p.2.2.2.val.val) : ℝ) : ℂ) *
    mixedKloostermanSum p.2.2.2.val (p.2.2.1 : ℤ) (p.2.1 : ℤ)

def typeISecondCSameSignRawSource {U V : ℝ} (D C P Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) : ℂ :=
  ∑ p : TypeISecondCIndex U V P Q Y hY, typeISecondCIndexCoefficient D hY B p *
    (DICutoff.schwartzPhi DICutoff.order ((p.2.2.2.val.val : ℝ) / C) *
      (𝓕 (DICutoff.schwartzPhi DICutoff.order))
        (((unitRegularSign negative : ℤ) : ℝ) * D * p.2.1 /
          ((p.1.val.val.2 : ℝ) * p.2.2.2.val.val)))

theorem typeISecondPhysicalArgument_nat {u v : ℕ} (q : MixedModulus u v) (m n : ℕ) :
    typeISecondPhysicalArgument u v q.val m n = mixedPhysicalArgument (n : ℤ) (m : ℤ) q := by
  simp only [typeISecondPhysicalArgument, mixedPhysicalArgument, mixedRealModulus,
    Int.natAbs_natCast, Nat.cast_mul]
  rw [mul_comm (m : ℝ) (n : ℝ)]
  congr 1 <;> ring

theorem typeISecondCIndexArgument_pos {U V P Q Y : ℝ} {hY : 100 * Real.exp 6 ≤ Y}
    (p : TypeISecondCIndex U V P Q Y hY) : 0 < typeISecondCIndexArgument p := by
  rw [typeISecondCIndexArgument, typeISecondPhysicalArgument_nat]
  exact mixedPhysicalArgument_pos (coprimePair_left_pos p.1)
    (by exact_mod_cast (frequencyWindow_pos p.2.2.1.property).ne')
    (by exact_mod_cast (frequencyWindow_pos p.2.1.property).ne') p.2.2.2.val

theorem typeISecondCSourceFrequency {P V C D : ℝ} (hP : 0 < P) (hV : 0 < V) (hC : 0 < C)
    (hD : 0 < D) (negative : Bool) :
    signedSourceFrequency negative P (2 * V * C / D) =
      (((unitRegularSign negative : ℤ) : ℝ) * D * P / (2 * V * C)) := by
  cases negative <;> simp only [signedSourceFrequency, unitRegularSign, Bool.false_eq_true,
    ite_false, ite_true, Int.cast_one, Int.cast_neg]
  all_goals field_simp <;> ring

theorem typeISecondCIndexPoint_integrable {U V P Q Y : ℝ} (C D : ℝ)
    (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool) (p : TypeISecondCIndex U V P Q Y hY) :
    Integrable (typeISecondCIndexPoint C D hY negative p) := by
  have hi := typeISecond_c_profile_integrable (signedSourceFrequency negative P (2 * V * C / D)) Y
    ((p.2.1 : ℝ) / P) ((p.2.2.1 : ℝ) / Q) ((p.1.val.val.2 : ℝ) / V)
    (typeISecondCPhaseScale Y P Q C p.1.val.val.1 p.1.val.val.2)
    (typeISecondCIndexArgument p) hY (typeISecondCIndexArgument_pos p)
  rw [← Measure.volume_eq_prod] at hi
  exact Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable hi

set_option maxHeartbeats 600000 in
theorem typeISecondCIndexPoint_inverse {U V D C P Q Y : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (p : TypeISecondCIndex U V P Q Y hY) :
    DICutoff.schwartzPhi DICutoff.order ((p.2.2.2.val.val : ℝ) / C) *
      (𝓕 (DICutoff.schwartzPhi DICutoff.order))
        (((unitRegularSign negative : ℤ) : ℝ) * D * p.2.1 /
          ((p.1.val.val.2 : ℝ) * p.2.2.2.val.val)) =
      ∫ ξ : ℂ, typeISecondCIndexPoint C D hY negative p ξ := by
  have hq := dyadicPairWindow_bounds (zero_lt_one.trans hU).le hV.le p.1.val
  have hc : 0 < (p.2.2.2.val.val : ℝ) := by
    have hh := p.2.2.2.val.property.1
    have hc : 0 < p.2.2.2.val.val := by nlinarith
    exact_mod_cast hc
  have hi := typeISecond_c_profile_dyadic_complex hY (zero_lt_one.trans hU) hV hP hQ hC hq.1 hq.2 hc
    (frequencyWindow_bounds hP.le p.2.1.property) (frequencyWindow_bounds hQ.le p.2.2.1.property)
    hscale (D := D) (ε := ((unitRegularSign negative : ℤ) : ℝ))
  rw [← typeISecondCSourceFrequency hP hV hC hD negative] at hi
  exact hi

set_option maxHeartbeats 600000 in
theorem typeISecondCSameSignIntegrand_eq_sum {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D C P Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (ξ : ℂ) :
    typeISecondCSameSignIntegrand hU hV D C P (2 * V * C / D) Q Y hY negative B ξ =
      ∑ p : TypeISecondCIndex U V P Q Y hY,
        typeISecondCIndexCoefficient D hY B p * typeISecondCIndexPoint C D hY negative p ξ := by
  classical
  simp only [Fintype.sum_sigma, typeISecondCSameSignIntegrand, sameSignSubfamilyGeometry,
    sameSignSubfamilyPhysicalTerm, sameSignMixedGeometry, typeISecondCHColumn, typeISecondCBColumn,
    starRingEnd_apply, star_star, mixedPhysicalGeometricSum, mul_sum]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  symm
  apply typeISecond_sum_subtype_eq
  intro x
  simp only [typeISecondCIndexCoefficient, typeISecondCIndexPoint, typeISecondCIndexArgument,
    typeISecondPhysicalArgument_nat, star_mixedKloostermanSum, Complex.real_smul, mixedRealModulus, Nat.cast_mul]
  rw [typeISecond_mixedKloosterman_comm x.val (m : ℤ) (n : ℤ)]
  have hu : (Real.sqrt (q.val.val.1 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast coprimePair_left_pos q)).ne'
  have huc : ((Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hu
  push_cast
  field_simp [hu, huc] <;> ring

set_option maxHeartbeats 600000 in
theorem typeISecondCSameSignRawSource_eq_integral {U V D C P Q Y : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    typeISecondCSameSignRawSource D C P Q Y hY negative B =
      ∫ ξ : ℂ, typeISecondCSameSignIntegrand hU hV D C P (2 * V * C / D) Q Y hY negative B ξ := by
  classical
  unfold typeISecondCSameSignRawSource
  simp_rw [typeISecondCIndexPoint_inverse hU hV hD hC hP hQ hY hscale negative, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun p _ ↦ (typeISecondCIndexPoint_integrable C D hY negative p).const_mul _)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ (typeISecondCSameSignIntegrand_eq_sum hU hV D C P Q Y hY negative B ξ).symm

end

end Erdos287.PairPrimeMoment
