import Erdos287.ClassicalDI.FactorableUpper.Level
import Erdos287.FactorableUpper.TwoStageFamily

namespace Erdos287.ClassicalDI.FactorableUpper

noncomputable section
open Finset Chen.LinearSieve Erdos287.FactorableUpper
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

variable {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι] {j : ℕ}

theorem separatedBox_wellFactorable (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hsmall : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) (z : ℕ)
    (p : Fin j → ℕ)
    (hps : List.ofFn p ∈ Chen.LinearSieve.rosserTerms P z true
      (N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7)))
    (b : Fin j → ℕ) (hb : ∀ i, dyadicIndex (p i) = b i)
    (c : ι → Fin j → ZMod q) (m : ι → ZMod q) (J : ℕ) :
    DivisorWellFactorable j (N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 8))
      (boxWeight (separatedBoxFactors P hP b c m J)) := by
  have hbox : List.Forall₂ (fun (b : BoxFactor) (p : ℕ) => b.bound ≤ 2 * (p : ℝ))
      (separatedBoxFactors P hP b c m J) (List.ofFn p) := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [separatedBoxFactors], ?_⟩
    intro i hi₁ hi₂
    have hi : i < j := by simpa using hi₂
    have hpP : p ⟨i, hi⟩ ∈ P :=
      (Chen.LinearSieve.mem_rosserTerms_factors P z true _ hps _ (by simp)).1
    simpa only [separatedBoxFactors, List.get_eq_getElem, List.getElem_ofFn] using
      dyadicPrimeFactor_bound hP hpP (hb ⟨i, hi⟩)
        (fun n => separatedPhase c m ⟨i, hi⟩ (logCode J n))
        (fun n => (norm_separatedPhase c m ⟨i, hi⟩ _).le)
  have h := rosserBox_wellFactorable P hP hN hsmall z hps
    (separatedBoxFactors P hP b c m J) hbox
  simpa only [separatedBoxFactors_length] using h


theorem rosserBoxComponent_wellFactorable (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℕ) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (hsmall : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) {j : ℕ} (b : Fin j → ℕ)
    (m : RosserRow j → ZMod (codeModulus N)) :
    DivisorWellFactorable j (N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 8))
      (rosserBoxComponent P hP z (N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7)) N b m) := by
  unfold rosserBoxComponent
  split_ifs with hb
  · obtain ⟨p, hp, hbp⟩ := hb
    exact separatedBox_wellFactorable P hP hN hsmall z (fun i => p i) hp b hbp _ m _
  · exact zero_wellFactorable _ _


def largeRosserLevel (N : ℝ) : ℝ :=
  N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7)

theorem largeRosserLevel_bounds {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    1 < largeRosserLevel N ∧ largeRosserLevel N ≤ N := by
  have hN1 : 1 < N := (by norm_num : (1 : ℝ) < 10 ^ 30).trans_le (encoding_scale_large_M26 hN)
  refine ⟨Real.one_lt_rpow hN1 (by norm_num [Erdos287.ClassicalDI.bs]), ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le hN1.le
    (by norm_num [Erdos287.ClassicalDI.bs])).trans_eq (Real.rpow_one N)

theorem rosserFamilyWeight_wellFactorable (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℕ) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (hsmall : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) (t : RosserFourierIndex N) :
    DivisorWellFactorable (10 ^ 18) (N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 8))
      (rosserFamilyWeight P hP z (largeRosserLevel N) N t) :=
  (rosserBoxComponent_wellFactorable P hP z hN hsmall (fun i => t.2.1 i) t.2.2).mono_order
    (by have := t.1.isLt; omega)


def twoStageArithmeticCoefficient (S : BoundingSieve) (P : Finset ℕ) (z : ℕ) (N : ℝ) :
    ArithmeticFunction ℂ :=
  rosserArithmeticCoefficient P z true (largeRosserLevel N) * smallPrimeCoefficient S N

def twoStageFamilyWeight (S : BoundingSieve) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℕ) (N : ℝ) [NeZero (codeModulus N)] (t : RosserFourierIndex N) :
    ArithmeticFunction ℂ :=
  rosserFamilyWeight P hP z (largeRosserLevel N) N t * smallPrimeCoefficient S N

theorem twoStageFamilyWeight_wellFactorable (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (z : ℕ) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (hsmall : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) (t : RosserFourierIndex N) :
    DivisorWellFactorable (10 ^ 18 + 3) (N ^ Erdos287.ClassicalDI.bs)
      (twoStageFamilyWeight S P hP z N t) :=
  smallPrimeConvolution_wellFactorable S hN _ _
    (rosserFamilyWeight_wellFactorable P hP z hN hsmall t)

theorem rosserArithmeticCoefficient_family_eq (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (z : ℕ) (hz : ∀ p ∈ P, p < z) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (hPN : ∀ p ∈ P, (p : ℝ) ≤ N)
    (hsmall : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) :
    rosserArithmeticCoefficient P z true (largeRosserLevel N) =
      ∑ t : RosserFourierIndex N,
        rosserFamilyCoefficient (largeRosserLevel N) t •
          rosserFamilyWeight P hP z (largeRosserLevel N) N t := by
  have hD := largeRosserLevel_bounds hN
  have hN1 : 1 < N := (by norm_num : (1 : ℝ) < 10 ^ 30).trans_le (encoding_scale_large_M26 hN)
  have hlen : ∀ ps ∈ rosserTerms P z true (largeRosserLevel N), ps.length ≤ 10 ^ 18 := by
    intro ps hps
    exact rosserTerms_length_le P hP z true hD.1 hD.2 hN1 (10 ^ 18) (by norm_num)
      (by intro p hp; convert hsmall p hp using 1 <;> norm_num) hps
  ext n
  rw [arithmetic_sum_apply]
  simp only [ArithmeticFunction.smul_map, smul_eq_mul]
  exact rosserArithmeticCoefficient_fourier_M26 P hP z hz hN hPN hD.1 hD.2 hlen n

set_option linter.constructorNameAsVariable false in
theorem twoStageArithmeticCoefficient_family_eq (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (z : ℕ) (hz : ∀ p ∈ P, p < z) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (hPN : ∀ p ∈ P, (p : ℝ) ≤ N)
    (hsmall : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) :
    twoStageArithmeticCoefficient S P z N = ∑ t : RosserFourierIndex N,
      rosserFamilyCoefficient (largeRosserLevel N) t • twoStageFamilyWeight S P hP z N t := by
  rw [twoStageArithmeticCoefficient, rosserArithmeticCoefficient_family_eq P hP z hz hN hPN hsmall,
    sum_mul]
  apply sum_congr rfl
  intro t ht
  simpa only [one_smul, mul_one, twoStageFamilyWeight] using arithmetic_smul_mul
    (rosserFamilyCoefficient (largeRosserLevel N) t) 1
    (rosserFamilyWeight P hP z (largeRosserLevel N) N t) (smallPrimeCoefficient S N)

theorem twoStageCoefficient_factorable (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (z : ℕ) (hz : ∀ p ∈ P, p < z) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (hPN : ∀ p ∈ P, (p : ℝ) ≤ N)
    (hsmall : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) :
    twoStageArithmeticCoefficient S P z N = (∑ t : RosserFourierIndex N,
      rosserFamilyCoefficient (largeRosserLevel N) t • twoStageFamilyWeight S P hP z N t) ∧
      (∑ t : RosserFourierIndex N, ‖rosserFamilyCoefficient (largeRosserLevel N) t‖) ≤
        (100 * Real.log N) ^ (4 * 10 ^ 18) ∧
      ∀ t : RosserFourierIndex N, DivisorWellFactorable (10 ^ 18 + 3)
        (N ^ Erdos287.ClassicalDI.bs) (twoStageFamilyWeight S P hP z N t) := by
  have hD := largeRosserLevel_bounds hN
  exact ⟨twoStageArithmeticCoefficient_family_eq S P hP z hz hN hPN hsmall,
    rosserFamilyCoefficient_l1_M26 hN hD.1 hD.2,
    twoStageFamilyWeight_wellFactorable S P hP z hN hsmall⟩


end
end Erdos287.ClassicalDI.FactorableUpper
