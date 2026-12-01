import Erdos287.KuznetsovRadial.SameSignMixedSourceGeometry
import Erdos287.DoubleHeight.MixedNeumannPetersson
import Erdos287.MaassPoincare.KloostermanReality

/-! The genuine mixed Neumann complement is the physical geometric trace minus its full holomorphic spectrum. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare HolomorphicPoincare SpectralProbe BesselTransform
open scoped Topology

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

lemma mixedLinearGeometricTerm_neumann_eq {u v : ℕ} (hu : 0 < u) {Y : ℝ}
    (g : LogTest Y) (n m : ℕ) (q : MixedModulus u v) :
    mixedLinearGeometricTerm n m (fun x => neumannProjection g x) q =
      ∑' k : ℕ, mixedNeumannArithmeticTerm g n m k q := by
  rw [mixedLinearGeometricTerm, star_mixedKloostermanSum]
  have harg : (mixedPhysicalArgument (n : ℤ) (m : ℤ) q : ℂ) =
      ((((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℝ) : ℂ) / (mixedRealModulus q : ℂ)) := by
    simp only [mixedPhysicalArgument, Int.natAbs_natCast, Complex.ofReal_div]
  rw [harg, neumannProjection]
  simp_rw [mixedNeumannArithmeticTerm]
  rw [tsum_mul_left]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
  ring

theorem summable_mixedLinearGeometricTerm_neumann {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {Y : ℝ} (g : LogTest Y) (n m : ℕ) (hm : 0 < m) :
    Summable (fun q : MixedModulus u v => mixedLinearGeometricTerm n m (fun x => neumannProjection g x) q) := by
  have hs := (summable_norm_mixedNeumannArithmeticTerm hu hv g n m hm).of_norm
  simpa only [Prod.swap, ← mixedLinearGeometricTerm_neumann_eq hu g n m] using hs.prod_symm.prod

lemma summable_mixedLinearGeometricTerm_physical {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Summable (fun q : MixedModulus u v => mixedLinearGeometricTerm n m g.physical q) := by
  classical
  let hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  let hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  let hl := div_pos (Real.exp_pos (-10)) hY
  apply summable_of_ne_finset_zero (s := mixedPhysicalModuli hu hv hn0 hm0 hl)
  intro q hq
  have hx : mixedPhysicalArgument (n : ℤ) (m : ℤ) q < Real.exp (-10) / Y :=
    lt_of_not_ge (fun h => hq ((mem_mixedPhysicalModuli_iff hu hv hn0 hm0 hl q).mpr h))
  have hz : g.physical (mixedPhysicalArgument (n : ℤ) (m : ℤ) q) = 0 := by
    by_contra h
    exact (not_le_of_gt hx) (logTest_physical_support g hY h).1
  simp only [mixedLinearGeometricTerm, hz, smul_zero, mul_zero]

theorem mixed_neumann_complement_geometry_eq {u v : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v) {Y : ℝ}
    (g : LogTest Y) (hY : 0 < Y) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (∑' q : MixedModulus u v, mixedLinearGeometricTerm n m
      (fun x => g.physical x - neumannProjection g x) q) =
      mixedPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) (by omega : 0 < u) hv
        (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne')
          (div_pos (Real.exp_pos (-10)) hY) g.physical -
        mixedNeumannHolomorphicSpectrum w (by omega : 0 < u) g n m := by
  let hu0 : 0 < u := by omega
  have hG := summable_mixedLinearGeometricTerm_physical hu0 hv g hY hn hm
  have hN := summable_mixedLinearGeometricTerm_neumann hu0 hv g n m hm
  have he (q : MixedModulus u v) : mixedLinearGeometricTerm n m
      (fun x => g.physical x - neumannProjection g x) q =
      mixedLinearGeometricTerm n m g.physical q -
        mixedLinearGeometricTerm n m (fun x => neumannProjection g x) q := by
    simp only [mixedLinearGeometricTerm, smul_sub, mul_sub]
  simp_rw [he]
  rw [hG.tsum_sub hN, mixedNeumannHolomorphicSpectrum_eq w hu hv g hn hm]
  congr 1
  · symm
    apply mixedPhysicalGeometricSum_eq_tsum_of_zero hu0 hv hn hm (div_pos (Real.exp_pos _) hY)
    intro x hx hxl
    by_contra hn
    exact (not_le_of_gt hxl) (logTest_physical_support g hY hn).1
  · apply tsum_congr
    intro q
    rw [mixedLinearGeometricTerm, star_mixedKloostermanSum]
    simp only [mixedPhysicalArgument, Int.natAbs_natCast, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one]
    ring

end

end Erdos287.KuznetsovRadial
