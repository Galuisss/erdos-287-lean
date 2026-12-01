import Erdos287.ClassicalDI.IntervalMean.Geometry
import Erdos287.ClassicalDI.IntervalMean.Basic
import Erdos287.SpectralProbe.TwoExchange.ProductMultiplicity

/-! The actual source trace as a finite family of smooth complete Kloosterman rectangles. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Finset SpectralProbe MaassPoincare KuznetsovRadial BesselTransform
open scoped Classical

set_option backward.isDefEq.respectTransparency false

def physicalRectangle (q : ℕ+) (Y : ℝ) (I : Finset ℤ) : ℂ :=
  ∑ n ∈ I, ∑ m ∈ I, positiveKloostermanCoefficient q n m *
    (Tests.phi Y (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / (q : ℝ)) : ℂ)

theorem weighted_physical_sum_eq {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (l : ℕ+) {n m : ℤ} (hn : 0 < n) (hm : 0 < m)
    (hnP : P ≤ (n : ℝ)) (hnP' : (n : ℝ) ≤ 2 * P)
    (hmP : P ≤ (m : ℝ)) (hmP' : (m : ℝ) ≤ 2 * P) :
    Tests.levelWeight (Real.log ((l : ℝ) / L)) * ordinaryPhysicalGeometricSum (l : ℕ) hn.ne' hm.ne'
      (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) (Tests.logTest Y hY).physical =
      ∑ c ∈ sourceExchangeLevels L P Y,
        Tests.levelWeight (Real.log ((l : ℝ) / L)) * levelKloostermanCoefficient l c n m *
          (Tests.logTest Y hY).physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ))) := by
  let hY0 := zero_lt_one.trans_le hY
  let hd := div_pos (Real.exp_pos (-10)) hY0
  let g := Tests.logTest Y hY
  let x := fun c : ℕ+ => 4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ))
  let F := fun c : ℕ+ => Tests.levelWeight (Real.log ((l : ℝ) / L)) *
    levelKloostermanCoefficient l c n m * g.physical (x c)
  have hp (c : ℕ+) : (0 : ℝ) < c := by exact_mod_cast c.pos
  have hnonzero (c : ℕ+) (hf : F c ≠ 0) :
      Tests.levelWeight (Real.log ((l : ℝ) / L)) ≠ 0 ∧ g.physical (x c) ≠ 0 := by
    constructor <;> intro hz <;> exact hf (by simp only [F, hz, zero_mul, mul_zero])
  have hT (c : ℕ+) (hf : F c ≠ 0) : c ∈ sourceExchangeLevels L P Y := by
    have hh := hnonzero c hf
    have hφ : Tests.phi Y (x c) ≠ 0 := by
      intro hz
      exact hh.2 (by simp only [g, Tests.logTest_physical, hz, Complex.ofReal_zero])
    exact (mem_sourceExchangeLevels L P Y c).mpr
      (Tests.source_geometric_modulus_window hL (hp l) (hp c) hP hY hnP hnP' hmP hmP' hh.1 hφ)
  have hS (c : ℕ+) (hf : F c ≠ 0) : c ∈ physicalLevelMultipliers l hn.ne' hm.ne' hd := by
    apply (mem_physicalLevelMultipliers_iff l c hn hm hd).mpr
    have h := (logTest_physical_support g hY0 (hnonzero c hf).2).1
    simpa only [x, mul_comm] using h
  calc
    _ = ∑ c ∈ physicalLevelMultipliers l hn.ne' hm.ne' hd, F c := by
      rw [← ordinaryPhysicalGeometricSum_eq_multipliers l hn hm hd g.physical, mul_sum]
      apply sum_congr rfl
      intro c hc
      rw [SpectralProbe.levelKloostermanCoefficient_comm c l n m]
      dsimp only [F, x]
      rw [mul_comm (c : ℝ) (l : ℝ)]
      ring
    _ = _ := sum_eq_sum_of_nonzero_support _ _ F (fun c _ hf => hT c hf) (fun c _ hf => hS c hf)

theorem sourceGeometry_eq_rectangles {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (I : Finset ℤ) (hn : ∀ n ∈ I, 0 < n) (hIP : InWindow I P) :
    sourceGeometry hY L I (fun _ => 1) (fun n hnI => (hn n hnI).ne') =
      ∑ p ∈ (positiveLevelRange ⌊9 * L⌋₊) ×ˢ (sourceExchangeLevels L P Y),
        Tests.levelWeight (Real.log ((p.1 : ℝ) / L)) * physicalRectangle (p.1 * p.2) Y I := by
  classical
  unfold sourceGeometry physicalBilinear
  simp only [star_one, one_mul]
  rw [sum_product]
  apply sum_congr rfl
  intro l hl
  simp only [mul_sum]
  have he (n m : I) := weighted_physical_sum_eq hL hP hY l (hn n n.property) (hn m m.property)
    (hIP n n.property).1 (hIP n n.property).2 (hIP m m.property).1 (hIP m m.property).2
  simp_rw [he]
  conv_lhs =>
    arg 2
    ext n
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro c hc
  unfold physicalRectangle
  simp only [mul_sum]
  rw [← sum_coe_sort I]
  apply sum_congr rfl
  intro n hnI
  rw [← sum_coe_sort I]
  apply sum_congr rfl
  intro m hmI
  rw [Tests.logTest_physical]
  simp only [levelKloostermanCoefficient, SpectralProbe.levelKloostermanCoefficient,
    PNat.mul_coe, Nat.cast_mul]
  ring

theorem source_product_moduli_bound {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 0 < Y)
    (p : ℕ+ × ℕ+) (hp : p ∈ (positiveLevelRange ⌊9 * L⌋₊) ×ˢ (sourceExchangeLevels L P Y)) :
    p.1 * p.2 ∈ positiveLevelRange ⌈1000000 * (P * Y)⌉₊ := by
  have hh := mem_product.mp hp
  have hl := (mem_positiveLevelRange_floor _ _).mp hh.1
  have hc := (mem_sourceExchangeLevels L P Y p.2).mp hh.2
  have hl0 : (0 : ℝ) < p.1 := by exact_mod_cast p.1.pos
  have hc0 : (0 : ℝ) < p.2 := by exact_mod_cast p.2.pos
  have hm := mul_le_mul hl hc.2 hc0.le (by positivity : 0 ≤ 9 * L)
  have he : 9 * L * (100000 * (P * Y / L)) = 900000 * (P * Y) := by field_simp <;> ring
  rw [he] at hm
  apply (mem_positiveLevelRange _ _).mpr
  have hcast : (((p.1 * p.2 : ℕ+) : ℕ) : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by
    simp only [PNat.mul_coe, Nat.cast_mul]
  have hle : (((p.1 * p.2 : ℕ+) : ℕ) : ℝ) ≤ (⌈1000000 * (P * Y)⌉₊ : ℝ) := by
    rw [hcast]
    have hwide : 900000*(P*Y)≤1000000*(P*Y) := by nlinarith [mul_pos hP hY]
    exact hm.trans (hwide.trans (Nat.le_ceil _))
  exact_mod_cast hle

end
end Erdos287.ClassicalDI.IntervalMean
