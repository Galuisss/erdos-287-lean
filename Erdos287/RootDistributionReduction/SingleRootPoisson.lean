import Erdos287.RootDistributionReduction.DoubleRootCRT
import Erdos287.DICutoff

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped SchwartzMap FourierTransform

def singleRootCutoffCount (M : ℝ) (q c v : ℕ) : ℂ := by
  classical
  exact ∑' u : ℤ, if (u : ZMod q) * (v : ZMod q) = (c : ZMod q) then
    DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) else 0

def singleRootFrequency (M : ℝ) (q c v : ℕ) [NeZero q] (h : ℤ) : ℂ :=
  (M / (q : ℝ) : ℂ) * (𝓕 (DICutoff.schwartzPhi DICutoff.order)) ((M / (q : ℝ)) * h) *
    Kloosterman.reciprocalPhase q (h * (c : ℤ)) (v : ZMod q)

theorem singleRootCutoffCount_eq_progression {M : ℝ} (hM : 0 < M) (q c v : ℕ)
    [NeZero q] (hc : c.Coprime q) :
    singleRootCutoffCount M q c v = if v.Coprime q then
      Poisson.progression (Poisson.rescale (DICutoff.schwartzPhi DICutoff.order) M hM.ne') q
        (longInverseResidue q c v) else 0 := by
  classical
  by_cases hv : v.Coprime q
  · rw [ite_eq_left hv]
    unfold singleRootCutoffCount Poisson.progression
    apply tsum_congr
    intro u
    simp only [int_product_long_residue q c v hc u]
    have hP : (v.Coprime q ∧ u ≡ (longInverseResidue q c v : ℤ) [ZMOD q]) ↔
      u ≡ (longInverseResidue q c v : ℤ) [ZMOD q] := by tauto
    simp only [hP, Poisson.rescale_apply]
  · rw [ite_eq_right hv]
    unfold singleRootCutoffCount
    have hz (u : ℤ) : (if (u : ZMod q) * (v : ZMod q) = (c : ZMod q) then
        DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) else 0) = 0 :=
      ite_eq_right (fun hu ↦ hv ((int_product_long_residue q c v hc u).mp hu).1)
    simp only [hz, tsum_zero]

theorem singleRootFrequency_phase (q c v : ℕ) [NeZero q] (hv : v.Coprime q) (h : ℤ) :
    fourier h ((longInverseResidue q c v : ℝ) / (q : ℝ) : UnitAddCircle) =
      Kloosterman.reciprocalPhase q (h * (c : ℤ)) (v : ZMod q) := by
  classical
  have hvu := (ZMod.isUnit_iff_coprime v q).mpr hv
  unfold longInverseResidue
  rw [DIPoisson.fourier_residue]
  simp only [Kloosterman.reciprocalPhase, hvu, ite_true, Int.cast_mul, Int.cast_natCast]
  congr 1
  ring

/-- The actual Type I long-variable cutoff produces the reciprocal phase
whose short-variable completion is the existing complete Kloosterman sum. -/
theorem singleRootCutoffCount_poisson {M : ℝ} (hM : 0 < M) (q c v : ℕ)
    [NeZero q] (hc : c.Coprime q) :
    singleRootCutoffCount M q c v = ∑' h : ℤ, singleRootFrequency M q c v h := by
  classical
  rw [singleRootCutoffCount_eq_progression hM q c v hc]
  by_cases hv : v.Coprime q
  · rw [ite_eq_left hv, Poisson.progression_eq_tsum_affine _ (NeZero.pos q)]
    have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have hp := Poisson.tsum_rescaled_affine (DICutoff.schwartzPhi DICutoff.order) (longInverseResidue q c v) hM hq
    simp_rw [singleRootFrequency_phase q c v hv] at hp
    simpa only [Poisson.rescale_apply, Int.cast_natCast, singleRootFrequency,
      Complex.real_smul, Complex.ofReal_div, mul_assoc, tsum_mul_left] using hp
  · rw [ite_eq_right hv]
    have hvu : ¬IsUnit (v : ZMod q) := fun h ↦ hv ((ZMod.isUnit_iff_coprime v q).mp h)
    simp only [singleRootFrequency, Kloosterman.reciprocalPhase, hvu, ite_false, mul_zero, tsum_zero]

theorem singleRootFrequency_short_completion (V : Finset ℕ) (β : ℕ → ℂ)
    (M : ℝ) (q c : ℕ) [NeZero q] (h : ℤ) :
    (∑ v ∈ V, β v * singleRootFrequency M q c v h) =
      (M / (q : ℝ) : ℂ) * (𝓕 (DICutoff.schwartzPhi DICutoff.order)) ((M / (q : ℝ)) * h) *
        ((q : ℂ)⁻¹ * ∑ m : ZMod q, (∑ v ∈ V, β v * ZMod.stdAddChar (m * (v : ZMod q))) *
          Kloosterman.sum q (-m) ((h * (c : ℤ) : ℤ) : ZMod q)) := by
  classical
  rw [← independent_reciprocal_completion V β q (h * (c : ℤ)), mul_sum]
  apply sum_congr rfl
  intro v hv
  unfold singleRootFrequency
  ring

theorem canonical_singleRootCutoffCount_poisson {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux r short a v : ℕ) [NeZero (r * short)]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : (r * short).Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime (r * short)) (ha : a ∈ retainedAuxiliaryRoots A e aux)
    [NeZero (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * (r * short)))]
    {M : ℝ} (hM : 0 < M) :
    singleRootCutoffCount M
      (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * (r * short)))
      (canonicalPrimeResidue A U e aux (r * short) a haux hmain) v =
      ∑' h : ℤ, singleRootFrequency M
        (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * (r * short)))
        (canonicalPrimeResidue A U e aux (r * short) a haux hmain) v h :=
  singleRootCutoffCount_poisson hM _ _ v (canonicalPrimeResidue_coprime A U e aux (r * short) a haux hmain hslope ha)

end

end Erdos287.PairPrimeMoment
