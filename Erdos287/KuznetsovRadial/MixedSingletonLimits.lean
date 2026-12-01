import Erdos287.KuznetsovRadial.MixedCutoffTwoLimits

/-! The genuine mixed-cusp two-limit theorem directly on two actual Fourier coefficient vectors. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

lemma bandCoefficientVector_singleton {N : ℕ} (hN : 0 < N) (U : ℝ) (n : ℤ) (hn : n ≠ 0)
    (hn0 : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0) :
    bandCoefficientVector hN U {n} (fun _ => 1) hn0 = bandRadialCoefficient hN U n hn := by
  classical
  unfold bandCoefficientVector
  let i : ({n} : Finset ℤ) := ⟨n, by simp⟩
  have hi (j : ({n} : Finset ℤ)) : j = i := by
    apply Subtype.ext
    exact Finset.mem_singleton.mp j.property
  rw [Fintype.sum_eq_single i (fun j hj => False.elim (hj (hi j)))]
  simp only [one_smul]
  rfl

theorem mixed_singleton_di_tendsto_of_cutoff_trace {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    {Y l : ℝ} (g : LogTest Y) (hY : 0 < Y) (hl : 0 < l)
    (hlower : ∀ z ∈ tsupport g.profile, l ≤ Real.exp z) (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))) g.physical D)
        (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) n hn))) atTop (𝓝 (G D)))
    (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))) g.physical)
        (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) n hn))) atTop (𝓝 L) := by
  classical
  have hnI : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0 := by intro k hk; rcases Finset.mem_singleton.mp hk with rfl; exact hn
  have hmI : ∀ k ∈ ({m} : Finset ℤ), k ≠ 0 := by intro k hk; rcases Finset.mem_singleton.mp hk with rfl; exact hm
  have hnP : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hmP : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hboundn : ∀ k ∈ ({n} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * n.natAbs := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    linarith
  have hboundm : ∀ k ∈ ({m} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * m.natAbs := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    linarith
  have hh := mixedDiBandPairing_tendsto_of_cutoff_trace w hu hv g hY hl hlower {m} {n}
    (fun _ => 1) (fun _ => 1) hmP hnP hmI hnI hboundm hboundn G L
    (fun D hD => by
      simpa only [mixedCutoffBandPairing, map_one,
        bandCoefficientVector_singleton _ _ m hm hmI,
        bandCoefficientVector_singleton _ _ n hn hnI] using hG D hD) hL
  simpa only [mixedDiBandPairing, map_one,
    bandCoefficientVector_singleton _ _ m hm hmI,
    bandCoefficientVector_singleton _ _ n hn hnI] using hh

end

end Erdos287.KuznetsovRadial
