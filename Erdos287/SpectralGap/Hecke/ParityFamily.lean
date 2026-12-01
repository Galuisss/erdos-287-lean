import Erdos287.SpectralGap.Hecke.ReflectionEigenspace

namespace Erdos287.SpectralGap.Hecke

open MaassPoincare

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- All genuine good-prime Hecke operators, Fricke, and geometric reflection. -/
def SymmetryIndex (N : ℕ) := GoodPrime N ⊕ Bool

def smallEigenSymmetry {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :
    SymmetryIndex N → allCuspLaplacianEigenSpace hN (lam : ℂ) →L[ℂ]
      allCuspLaplacianEigenSpace hN (lam : ℂ)
  | .inl p => smallEigenHecke hN lam h0 hle p
  | .inr false => smallEigenFricke hN lam h0 hle
  | .inr true => smallEigenReflection hN lam h0 hle

lemma smallEigenSymmetry_isSymmetric {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) (i : SymmetryIndex N) :
    (smallEigenSymmetry hN lam h0 hle i).toLinearMap.IsSymmetric := by
  cases i with
  | inl p => exact smallEigenHecke_isSymmetric hN lam h0 hle p
  | inr b => cases b
             exact smallEigenFricke_isSymmetric hN lam h0 hle
             exact smallEigenReflection_isSymmetric hN lam h0 hle

lemma smallEigenSymmetry_commute {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) (i j : SymmetryIndex N) :
    Commute (smallEigenSymmetry hN lam h0 hle i).toLinearMap
      (smallEigenSymmetry hN lam h0 hle j).toLinearMap := by
  cases i with
  | inl p =>
    cases j with
    | inl q =>
      by_cases hpq : p = q
      · subst q; exact Commute.refl _
      · exact smallEigenHecke_pairwise_commute hN lam h0 hle hpq
    | inr b =>
      cases b
      · exact (smallEigenFricke_commute_Hecke hN lam h0 hle p).symm
      · exact (smallEigenReflection_commute_Hecke hN lam h0 hle p).symm
  | inr b =>
    cases j with
    | inl p =>
      cases b
      · exact smallEigenFricke_commute_Hecke hN lam h0 hle p
      · exact smallEigenReflection_commute_Hecke hN lam h0 hle p
    | inr c =>
      cases b <;> cases c
      · exact Commute.refl _

      · exact (smallEigenReflection_commute_Fricke hN lam h0 hle).symm
      · exact smallEigenReflection_commute_Fricke hN lam h0 hle
      · exact Commute.refl _

lemma smallEigenSymmetry_pairwise_commute {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) :
    Pairwise (fun i j : SymmetryIndex N => Commute (smallEigenSymmetry hN lam h0 hle i).toLinearMap
      (smallEigenSymmetry hN lam h0 hle j).toLinearMap) :=
  fun i j _ => smallEigenSymmetry_commute hN lam h0 hle i j

end

end Erdos287.SpectralGap.Hecke
