import Erdos287.KuznetsovRadial.SameSignOrdinarySourceGeometry
import Erdos287.KuznetsovRadial.SameSignNeumannPetersson
import Erdos287.KuznetsovRadial.SameSignNeumannDiagonal
import Erdos287.MaassPoincare.KloostermanReality

/-! The ordinary Neumann complement and its exact native holomorphic diagonal. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare HolomorphicPoincare SpectralProbe BesselTransform
open scoped Topology

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

lemma ordinaryLinearGeometricTerm_neumann_eq {N : ℕ} {Y : ℝ}
    (g : LogTest Y) (n m : ℕ) (q : Modulus N) :
    ordinaryLinearGeometricTerm n m (fun x => neumannProjection g x) q =
      ∑' k : ℕ, neumannArithmeticTerm g n m k q := by
  rw [ordinaryLinearGeometricTerm, star_kloostermanSum]
  have harg : (ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q : ℂ) =
      ((4 * Real.pi * Real.sqrt ((n : ℝ) * m) : ℂ) / (q.val : ℂ)) := by
    simp only [ordinaryPhysicalArgument, Int.natAbs_natCast, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  rw [harg, neumannProjection]
  simp_rw [neumannArithmeticTerm]
  rw [tsum_mul_left]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  ring

theorem summable_ordinaryLinearGeometricTerm_neumann {N : ℕ}
    {Y : ℝ} (g : LogTest Y) (n m : ℕ) (hm : 0 < m) :
    Summable (fun q : Modulus N => ordinaryLinearGeometricTerm n m (fun x => neumannProjection g x) q) := by
  have hs := (summable_norm_neumannArithmeticTerm g (N := N) n m hm).of_norm
  simpa only [Prod.swap, ← ordinaryLinearGeometricTerm_neumann_eq g n m] using hs.prod_symm.prod

lemma summable_ordinaryLinearGeometricTerm_physical {N : ℕ}
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Summable (fun q : Modulus N => ordinaryLinearGeometricTerm n m g.physical q) := by
  classical
  let hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  let hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  let hl := div_pos (Real.exp_pos (-10)) hY
  apply summable_of_ne_finset_zero (s := ordinaryPhysicalModuli N hn0 hm0 hl)
  intro q hq
  have hx : ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q < Real.exp (-10) / Y :=
    lt_of_not_ge (fun h => hq ((mem_ordinaryPhysicalModuli_iff hn0 hm0 hl q).mpr h))
  have hz : g.physical (ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q) = 0 := by
    by_contra h
    exact (not_le_of_gt hx) (logTest_physical_support g hY h).1
  simp only [ordinaryLinearGeometricTerm, hz, smul_zero, mul_zero]

/-- The actual ordinary holomorphic diagonal cancels the inverse-source mass exactly. -/
theorem ordinary_neumann_complement_geometry_eq {N : ℕ} [NeZero N] {Y : ℝ}
    (g : LogTest Y) (hY : 0 < Y) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (if n = m then hankelSourceTransform g 1 / (2 * Real.pi : ℂ) else 0) +
      (∑' q : Modulus N, ordinaryLinearGeometricTerm n m
        (fun x => g.physical x - neumannProjection g x) q) =
      ordinaryPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) N
        (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne')
          (div_pos (Real.exp_pos (-10)) hY) g.physical - neumannHolomorphicSpectrum g N n m := by
  have hG := summable_ordinaryLinearGeometricTerm_physical (N := N) g hY hn hm
  have hN := summable_ordinaryLinearGeometricTerm_neumann (N := N) g n m hm
  have he (q : Modulus N) : ordinaryLinearGeometricTerm n m
      (fun x => g.physical x - neumannProjection g x) q =
      ordinaryLinearGeometricTerm n m g.physical q -
        ordinaryLinearGeometricTerm n m (fun x => neumannProjection g x) q := by
    simp only [ordinaryLinearGeometricTerm, smul_sub, mul_sub]
  have hphys : (∑' q : Modulus N, ordinaryLinearGeometricTerm n m g.physical q) =
      ordinaryPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) N
        (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne')
          (div_pos (Real.exp_pos (-10)) hY) g.physical := by
    symm
    apply ordinaryPhysicalGeometricSum_eq_tsum_of_zero hn hm (div_pos (Real.exp_pos _) hY)
    intro x hx hxl
    by_contra hn
    exact (not_le_of_gt hxl) (logTest_physical_support g hY hn).1
  have hneu : (∑' q : Modulus N, ordinaryLinearGeometricTerm n m (fun x => neumannProjection g x) q) =
      ∑' q : Modulus N, kloostermanSum q.val n m / (q.val : ℂ) *
        neumannProjection g (((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℂ) / (q.val : ℂ)) := by
    apply tsum_congr
    intro q
    rw [ordinaryLinearGeometricTerm_neumann_eq, neumannProjection, ← tsum_mul_left]
    rfl
  simp_rw [he]
  rw [hG.tsum_sub hN, hphys, hneu, neumannHolomorphicSpectrum_eq g hn hm,
    neumannDiagonal_eq_hankelSource]
  by_cases hnm : n = m <;> simp only [hnm, ↓reduceIte] <;> ring


end

end Erdos287.KuznetsovRadial
