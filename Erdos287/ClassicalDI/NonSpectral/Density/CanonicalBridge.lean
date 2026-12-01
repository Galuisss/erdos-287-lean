import Erdos287.ClassicalDI.Dispersion.Canonical
import Erdos287.RootDistributionReduction.TotientMain.CanonicalBridge

namespace Erdos287.ClassicalDI.NonSpectral.Density

noncomputable section

open Finset Erdos287.SinglePrimeMoment Erdos287.PairPrimeMoment
open Erdos287.PairPrimeMoment.TotientMain

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- Every original retained label is kept, with the canonical bad-label gate. -/
theorem actualCanonicalRootDensity_eq_rootDensity {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : 1 < N) {aux q : ℕ}
    (haux : aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support)
    (hq : 0 < q) (hqW : q.Coprime (SieveModel.modulus A)) :
    Dispersion.actualCanonicalRootDensity A e N hN q aux =
      rootDensity A SieveModel.preCutoff e (SieveModel.markedCoefficients e N hN) aux q := by
  classical
  have hauxN : (aux : ℝ) ≤ N ^ (2 * δ) := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp haux
    have hs := mem_product.mp hp
    exact Dispersion.retained_merged_label_bound e hN hs.1 hs.2
  have hslope : (A.primeSlopes (e (.inl 1))).Coprime q := by
    apply Nat.coprime_of_dvd'
    intro p hp hps hpq
    exact hqW.gcd_eq_one ▸ Nat.dvd_gcd hpq (slope_prime_dvd_preSieve A _ _ hp hps)
  by_cases hgood : Dispersion.poissonLabelGood A e N 1 aux q
  · rw [Dispersion.actualCanonicalRootDensity, dif_pos hgood, rootDensity,
      dif_pos ⟨hgood.2.1, by simpa only [mul_one, SieveModel.modulus] using hgood.2.2.2.2.1⟩]
  · rw [Dispersion.actualCanonicalRootDensity, dif_neg hgood]
    unfold rootDensity
    split_ifs with h
    · have hnsq : ¬Squarefree aux := by
        intro hs
        exact hgood ⟨hs, h.1, hauxN, by simpa only [mul_one] using hq,
          by simpa only [mul_one, SieveModel.modulus] using h.2,
          by simpa only [mul_one] using hslope⟩
      symm
      unfold retainedCanonicalDensity
      apply sum_eq_zero
      intro a ha
      have hz : retainedRootCoefficient A SieveModel.preCutoff e
          (SieveModel.markedCoefficients e N hN) aux a h.1 = 0 := by
        by_contra hc
        exact hnsq (retainedLabelCoefficient_squarefree A e _
          (retainedRootRepresentative_spec A SieveModel.preCutoff aux a h.1).2
          (fun d hd j => Dispersion.markedCoefficients_squarefree e hN hd j) hc)
      rw [hz, zero_div]
    · rfl

theorem canonicalRetainedMain_eq_finiteMain {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N)
    {q : ℕ} (hq : 0 < q) (hqW : q.Coprime (SieveModel.modulus A)) :
    Dispersion.canonicalRetainedMain A e N hN q = (A.primeSlopes (e (.inl 0)) : ℂ)⁻¹ *
      (finiteMain (SieveModel.modulus A * q) (SieveModel.markedCoefficients e N hN) : ℂ) := by
  have hroot := rootMain_eq_finiteMain A SieveModel.preCutoff e
    (SieveModel.markedCoefficients e N hN) q
    (fun d hd => (SieveModel.markedCoefficients_support e hN hd).1) hqW
  rw [rootMain_eq_sum_rootDensity] at hroot
  have hcast := congrArg Complex.ofReal hroot
  push_cast at hcast
  change Dispersion.canonicalRetainedMain A e N hN q =
    (A.primeSlopes (e (.inl 0)) : ℂ)⁻¹ *
      (finiteMain (preSieveModulus SieveModel.preCutoff A.modulus * q) (SieveModel.markedCoefficients e N hN) : ℂ)
  rw [← hcast]
  unfold Dispersion.canonicalRetainedMain
  apply sum_congr rfl
  intro aux haux
  exact congrArg Complex.ofReal (actualCanonicalRootDensity_eq_rootDensity A e hN haux hq hqW)

end
end Erdos287.ClassicalDI.NonSpectral.Density
