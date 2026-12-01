import Erdos287.SpectralGap.Hecke.ParityJointBasis

namespace Erdos287.SpectralGap.Hecke

open MaassPoincare

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem parityBasis_hecke {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) (p : GoodPrime N) :
    heckeCorrespondence hN p.property.1.pos (parityBasis hN lam h0 hle i).val =
      parityCharacter hN lam h0 hle i (.inl p) • (parityBasis hN lam h0 hle i).val :=
  congrArg Subtype.val (parityBasis_eigen hN lam h0 hle i (.inl p))

theorem parityBasis_fricke {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) :
    frickeUnitary hN (parityBasis hN lam h0 hle i).val =
      parityCharacter hN lam h0 hle i (.inr false) • (parityBasis hN lam h0 hle i).val :=
  congrArg Subtype.val (parityBasis_eigen hN lam h0 hle i (.inr false))

theorem parityBasis_reflection {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) :
    Reflection.unitary N (parityBasis hN lam h0 hle i).val =
      parityCharacter hN lam h0 hle i (.inr true) • (parityBasis hN lam h0 hle i).val :=
  congrArg Subtype.val (parityBasis_eigen hN lam h0 hle i (.inr true))

/-- Both actual unitary geometric involutions have signs on every common basis vector. -/
theorem parityCharacter_sign {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) (b : Bool) :
    parityCharacter hN lam h0 hle i (.inr b) = 1 ∨ parityCharacter hN lam h0 hle i (.inr b) = -1 := by
  let v := parityBasis hN lam h0 hle i
  have hv : ‖v‖ = 1 := (parityBasis hN lam h0 hle).orthonormal.norm_eq_one i
  have he := parityBasis_eigen hN lam h0 hle i (.inr b)
  have hnorm : ‖smallEigenSymmetry hN lam h0 hle (.inr b) v‖ = ‖v‖ := by
    cases b
    · exact (frickeUnitary hN).norm_map v.val
    · exact (Reflection.unitary N).norm_map v.val
  have hh := congrArg norm he
  change ‖smallEigenSymmetry hN lam h0 hle (.inr b) v‖ =
    ‖parityCharacter hN lam h0 hle i (.inr b) • v‖ at hh
  rw [hnorm, norm_smul, hv, mul_one] at hh
  have hr := parityCharacter_real hN lam h0 hle i (.inr b)
  have hab : |(parityCharacter hN lam h0 hle i (.inr b)).re| = 1 := by
    rw [← hr, Complex.norm_real, Real.norm_eq_abs] at hh
    exact hh.symm
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hab with hs | hs
  · left
    rw [← hr, hs]
    simp
  · right
    rw [← hr, hs]
    simp

end

end Erdos287.SpectralGap.Hecke
