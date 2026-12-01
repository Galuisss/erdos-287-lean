module

public import Erdos287.SpectralGap.DomainApproximation
public import Erdos287.SpectralGap.PeriodicCompactBounds
public import Erdos287.SpectralGap.GlobalCuspTailReal
public import Erdos287.SpectralGap.CompactApproximation

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

lemma exists_nat_inverse_square_lt {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ T / (K : ℝ) ^ 2 < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 + T / ε)
  have hK1 : 1 < (K : ℝ) := by linarith [div_nonneg hT hε.le]
  have hTK : T < (K : ℝ) * ε := (div_lt_iff₀ hε).mp (by linarith : T / ε < (K : ℝ))
  refine ⟨K, by exact_mod_cast hK1.le, ?_⟩
  apply (div_lt_iff₀ (sq_pos_of_pos (by linarith : (0 : ℝ) < K))).mpr
  have hm : (K : ℝ) * ε ≤ (K : ℝ) ^ 2 * ε :=
    mul_le_mul_of_nonneg_right (by nlinarith : (K : ℝ) ≤ (K : ℝ) ^ 2) hε.le
  nlinarith

def allCuspidalDomainFamily {N : ℕ} (hN : 0 < N) (C D : ℝ) :
    Set (Lp ℂ 2 (volume.restrict (congruenceDomain N))) :=
  {u | ∃ F : smoothL2Domain N, u = domainValue F ∧ IsAllCuspidal hN F ∧
    (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) ≤ C ∧
    IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N) ∧
    (∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) ≤ D}

/-- Genuine global Rellich compactness for all-cuspidal smooth vectors on the actual congruence
surface, with their true value and Dirichlet-energy budgets. -/
theorem isCompact_closure_allCuspidalDomainFamily {N : ℕ} (hN : 0 < N)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) :
    IsCompact (closure (allCuspidalDomainFamily hN C D)) := by
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  apply totallyBounded_of_compact_approximations
  intro ε hε
  let G := 2 * (Nat.card (CongruenceCoset N) : ℝ) * (N : ℝ) ^ 3 * (1 + Real.pi)
  let T := G * D
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hT : 0 ≤ T := mul_nonneg hG hD
  have hδ : 0 < ε ^ 2 / 2 := by positivity
  obtain ⟨H, hH1, hHsmall⟩ := exists_nat_inverse_square_lt hT hδ
  have hHreal : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hcore := isCompact_congruenceCore hN (H : ℝ)
  obtain ⟨b, B, hb, hbB, J, hcover⟩ := compact_subset_finite_cuspBoxes hcore
  let S := (J.card : ℝ) * ((1 / b ^ 2) * (1 + Real.pi / ((N : ℝ) * b))) * D
  have hS : 0 ≤ S := by dsimp [S]; positivity
  obtain ⟨K, hK1, hKsmall⟩ := exists_nat_inverse_square_lt hS hδ
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK1)
  let Q : Set (BoundedContinuousFunction UpperHalfPlane ℂ) := closure {g |
    ∃ F : smoothL2Domain N, g = clippedPartialSum F (horizontalCutoff K) hb hbB.le ∧
      (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) ≤ C ∧
      IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N) ∧
      (∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) ≤ D}
  have hQ : IsCompact Q := isCompact_closure_clippedPartialSum hN (horizontalCutoff K) hb hbB hC hD
  let A := domainCoreApproximation hN (congruenceCore N H) hcore.measurableSet
  refine ⟨A '' Q, hQ.image A.continuous, ?_⟩
  rintro u ⟨F, rfl, hCusp, hmass, hE, henergy⟩
  let g := clippedPartialSum F (horizontalCutoff K) hb hbB.le
  refine ⟨A g, ⟨g, subset_closure ⟨F, rfl, hmass, hE, henergy⟩, rfl⟩, ?_⟩
  have hlocal : (K : ℝ) ^ 2 * (∫ z in congruenceCore N H, ‖F.val z - g z‖ ^ 2) ≤ S :=
    (smooth_compact_fourier_tail_le hN F hE hcore hb hbB.le J hcover K).trans
      (mul_le_mul_of_nonneg_left henergy (by positivity))
  have hlocal' : (∫ z in congruenceCore N H, ‖F.val z - g z‖ ^ 2) ≤ S / (K : ℝ) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hKpos)).mpr
    nlinarith
  have htail : (∫ z in congruenceDomain N \ congruenceCore N H, ‖F.val z‖ ^ 2) ≤ T / (H : ℝ) ^ 2 := by
    apply (global_cusp_tail_integral_le_inverse_square hN F hE hCusp hHreal).trans
    have hh := mul_le_mul_of_nonneg_left henergy (show 0 ≤ G / (H : ℝ) ^ 2 by positivity)
    convert hh using 1 <;> dsimp [G, T] <;> ring
  have herr := (domainCoreApproximation_error_le hN F hcore g).trans (add_le_add hlocal' htail)
  change ‖domainValue F - A g‖ ^ 2 ≤ _ at herr
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (domainValue F - A g)]

end

end Erdos287.SpectralGap
