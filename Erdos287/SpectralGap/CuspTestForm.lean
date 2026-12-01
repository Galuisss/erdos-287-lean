module

public import Erdos287.SpectralGap.CuspOrbitTests

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups ContDiff ComplexConjugate

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma inner_compactCuspHeightTest_smooth {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {a A b : ℝ} (ha : 0 < a)
    (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A) (hb : 0 < b) (hba : b ≤ a)
    (F : smoothL2Domain N) :
    inner ℂ (smoothL2Embedding N F)
      (cuspHeightTest hN g hb φ (compactHeight_memLp_strip hφ.continuous ha hcut b)) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (modularCuspChart hN F g) 0 y)) := by
  rw [inner_cuspHeightTest_smooth]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun y hy => hb.trans_le hy)
  intro y hy
  have hφ0 : φ y = 0 := by
    by_contra hn
    exact hy.2 (hba.trans (hcut y hn).1)
  simp only [hφ0, zero_mul, smul_zero]

/-- The actual adjoint height test at every normalized modular cusp has a genuine smooth
representative and a genuine lift in the original completed Friedrichs form. -/
theorem compactCuspHeightTest_exists_smoothForm {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {a A b : ℝ} (ha : 0 < a)
    (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A) (hb : 0 < b) (hba : b ≤ a) :
    ∃ (P : smoothL2Domain N)
      (hE : IntegrableOn (PeriodizationEnergy.energy P.val) (congruenceDomain N))
      (v : SurfaceFormDomain hN),
      smoothL2Embedding N P = cuspHeightTest hN g hb φ
        (compactHeight_memLp_strip hφ.continuous ha hcut b) ∧
      (surfaceEnergyEmbedding hN).j v = cuspHeightTest hN g hb φ
        (compactHeight_memLp_strip hφ.continuous ha hcut b) ∧
      FormJet.completionJet hN v = FormJet.jet P hE := by
  obtain ⟨P, hE, v, hv, hjet, _horbit, hpair⟩ := exists_native_cuspOrbitTest hN g hφ ha hcut
  have he : smoothL2Embedding N P = cuspHeightTest hN g hb φ
      (compactHeight_memLp_strip hφ.continuous ha hcut b) := by
    apply sub_eq_zero.mp
    apply (smoothL2Embedding_denseRange hN).eq_zero_of_inner_right ℂ
    intro F
    rw [inner_sub_right, hpair,
      inner_compactCuspHeightTest_smooth hN g hφ ha hcut hb hba F, sub_self]
  exact ⟨P, hE, v, he, hv.trans he, hjet⟩

end

end Erdos287.SpectralGap
