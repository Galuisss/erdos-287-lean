import Erdos287.RootDistributionReduction.ModerateTypeI.RamanujanPayment.Density

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap

attribute [local irreducible] sieveDimension M26

def unitWFCoprimePrefixRamanujanCorrection {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (R S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) (H : ℕ → ℕ → ℕ → ℝ) : ℂ := by
  classical
  exact ∑ d ∈ (Icc 1 D).filter (· ≤ K), (ArithmeticFunction.moebius d : ℂ) *
    ∑ r ∈ Icc 1 R, ∑ s ∈ Icc 1 S, if d ∣ r ∧ d ∣ s then squarefreeArithmeticFactor g s *
      ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
        if (r * s, aux) ∈ P then ∑ v ∈ V, β v *
          actualUnitLabelRamanujanCorrection A e N hN f (ψ v) (H s aux r) s aux r v else 0
    else 0

theorem unitWFCoprimePrefixRamanujanCorrection_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (R S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) (H : ℕ → ℕ → ℕ → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hatom : ∀ r ∈ Icc 1 R, ∀ s ∈ Icc 1 S,
      ∀ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
      (r * s, aux) ∈ P → ∀ v ∈ V,
      ‖actualUnitLabelRamanujanCorrection A e N hN f (ψ v) (H s aux r) s aux r v‖ ≤
        C * actualSplitRootDensityMass A e N hN f s aux r) :
    ‖unitWFCoprimePrefixRamanujanCorrection A e N hN f g P R S K D V β ψ H‖ ≤
      C * (∑ v ∈ V, ‖β v‖) * wfCoprimePrefixDensityMass A e N hN f g R S K D := by
  classical
  let B := C * (∑ v ∈ V, ‖β v‖)
  have hB : 0 ≤ B := mul_nonneg hC (sum_nonneg fun _ _ ↦ norm_nonneg _)
  have haux (r : ℕ) (hr : r ∈ Icc 1 R) (s : ℕ) (hs : s ∈ Icc 1 S) :
      ‖∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
        if (r * s, aux) ∈ P then ∑ v ∈ V, β v *
          actualUnitLabelRamanujanCorrection A e N hN f (ψ v) (H s aux r) s aux r v else 0‖ ≤
        B * ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
          actualSplitRootDensityMass A e N hN f s aux r := by
    rw [mul_sum]
    apply norm_sum_le_of_le
    intro aux ha
    by_cases hp : (r * s, aux) ∈ P
    · rw [ite_eq_left hp]
      calc
        _ ≤ ∑ v ∈ V, ‖β v‖ * (C * actualSplitRootDensityMass A e N hN f s aux r) := by
          apply norm_sum_le_of_le
          intro v hv
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hatom r hr s hs aux ha hp v hv) (norm_nonneg _)
        _ = _ := by rw [← sum_mul]; dsimp [B]; ring
    · rw [ite_eq_right hp, norm_zero]
      exact mul_nonneg hB (actualSplitRootDensityMass_nonneg A e N hN f s aux r)
  unfold unitWFCoprimePrefixRamanujanCorrection wfCoprimePrefixDensityMass
  change ‖_‖ ≤ B * _
  rw [mul_sum]
  apply norm_sum_le_of_le
  intro d hd
  rw [norm_mul]
  have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  apply (mul_le_mul_of_nonneg_right hmu (norm_nonneg _)).trans
  rw [one_mul, mul_sum]
  apply norm_sum_le_of_le
  intro r hr
  rw [mul_sum]
  apply norm_sum_le_of_le
  intro s hs
  by_cases hdiv : d ∣ r ∧ d ∣ s
  · rw [ite_eq_left hdiv, ite_eq_left hdiv, norm_mul]
    apply (mul_le_mul_of_nonneg_left (haux r hr s hs) (norm_nonneg _)).trans_eq
    ring
  · simp [hdiv]

theorem unitWFCoprimePrefixRamanujanCorrection_joint_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (P : Finset (ℕ × ℕ)) (R S D : ℕ) (hR : (R : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (hRS : ((R * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (M Y : ℕ) (hM : 2 ≤ M) (hY : 0 < Y) (j i : ℕ)
    (hMR : ((2 * M - 1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (X Z : ℝ)
    (V : Finset ℕ) (β : ℕ → ℂ) (hMv : ∀ v ∈ V, (M : ℝ) * v ≤ Y)
    (hβ : (∑ v ∈ V, ‖β v‖) ≤ N ^ (3 / 4 + 3 * DITail.omega))
    (H : ℕ → ℕ → ℕ → ℝ)
    (hQ : ∀ r ∈ Icc 1 R, ∀ s ∈ Icc 1 S,
      ∀ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
      (r * s, aux) ∈ P →
      ((A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s)) : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) :
    ‖unitWFCoprimePrefixRamanujanCorrection A e N hN f g P R S ⌊N ^ typeISmoothingExponent⌋₊ D V β
      (fun v ↦ typeIJointSchwartz DICutoff.order
        (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) (by omega)) (typeILongWidth N Y)
        j i (M - 1) (2 * M - 1) (by omega) X Z v) H‖ ≤ N ^ (79 / 100 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  refine (unitWFCoprimePrefixRamanujanCorrection_bound A e N hN f g P R S _ D V β _ H
    (N ^ (30 * typeISmoothingExponent + 20 * DITail.omega)) (by positivity) ?_).trans ?_
  · intro r hr s hs aux ha hp v hv
    exact actualUnitLabelRamanujanCorrection_joint_bound_M26 A e hN f M Y hM hY j i hMR X Z
      (H s aux r) s aux r v (hMv v hv) (hQ r hr s hs aux ha hp)
  · calc
      _ ≤ N ^ (30 * typeISmoothingExponent + 20 * DITail.omega) * N ^ (3 / 4 + 3 * DITail.omega) *
          (N ^ typeISmoothingExponent * N ^ (7 * DITail.omega)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hβ (by positivity))
          ((wfCoprimePrefixDensityMass_M26 A e hN f g hf hg R S _ D hR hS hRS).trans
            (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)))
          (wfCoprimePrefixDensityMass_nonneg A e N hN f g R S _ D) (by positivity)
      _ = N ^ (3 / 4 + 31 * typeISmoothingExponent + 30 * DITail.omega) := by
        rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent, DITail.omega])

end

end Erdos287.PairPrimeMoment
