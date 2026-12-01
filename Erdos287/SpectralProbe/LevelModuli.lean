import Erdos287.SpectralProbe.LevelMellinSum
import Erdos287.KuznetsovRadial.OrdinaryCutoffTrace

namespace Erdos287.SpectralProbe

noncomputable section

open MaassPoincare KuznetsovRadial

set_option backward.isDefEq.respectTransparency false

def levelModulusEquiv (c : ℕ+) : ℕ+ ≃ Modulus (c : ℕ) where
  toFun l := ⟨(l : ℕ) * (c : ℕ), Nat.mul_pos l.pos c.pos, dvd_mul_left _ _⟩
  invFun q := ⟨q.val / (c : ℕ), Nat.div_pos (Nat.le_of_dvd q.property.1 q.property.2) c.pos⟩
  left_inv l := by apply Subtype.ext; exact Nat.mul_div_cancel _ c.pos
  right_inv q := by apply Subtype.ext; exact Nat.div_mul_cancel q.property.2

theorem levelModulusEquiv_val (c l : ℕ+) :
    ((levelModulusEquiv c) l).val = (l : ℕ) * (c : ℕ) := rfl

theorem levelModulusEquiv_physicalArgument (c l : ℕ+) {n m : ℤ} (hn : 0 < n) (hm : 0 < m) :
    ordinaryPhysicalArgument n m ((levelModulusEquiv c) l) =
      4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ)) := by
  have hnA : (n.natAbs : ℝ) = (n : ℝ) := by rw [Nat.cast_natAbs, abs_of_nonneg hn.le]
  have hmA : (m.natAbs : ℝ) = (m : ℝ) := by rw [Nat.cast_natAbs, abs_of_nonneg hm.le]
  simp only [ordinaryPhysicalArgument, levelModulusEquiv_val, hnA, hmA, Nat.cast_mul]

def levelOrdinaryGeometricTerm {N : ℕ} (q : Modulus N) (n m : ℤ) (φ : ℝ → ℂ) : ℂ :=
  star (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) *
    ((1 / (q.val : ℝ) : ℝ) • φ (ordinaryPhysicalArgument n m q))

theorem levelModulusEquiv_geometricTerm (c l : ℕ+) {n m : ℤ} (hn : 0 < n) (hm : 0 < m)
    (φ : ℝ → ℂ) :
    levelKloostermanCoefficient l c n m *
      φ (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ))) =
      levelOrdinaryGeometricTerm ((levelModulusEquiv c) l) n m φ := by
  unfold levelOrdinaryGeometricTerm
  rw [levelModulusEquiv_physicalArgument c l hn hm]
  change (star (Kloosterman.sum ((levelModulusEquiv c) l).val _ _) /
    (((levelModulusEquiv c) l).val : ℂ)) * _ = _
  rw [Complex.real_smul]
  push_cast
  ring

def physicalLevelMultipliers (c : ℕ+) {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    {d : ℝ} (hd : 0 < d) : Finset ℕ+ :=
  (ordinaryPhysicalModuli (c : ℕ) hn hm hd).map (levelModulusEquiv c).symm.toEmbedding

theorem ordinaryPhysicalGeometricSum_eq_multipliers (c : ℕ+) {n m : ℤ}
    (hn : 0 < n) (hm : 0 < m) {d : ℝ} (hd : 0 < d) (φ : ℝ → ℂ) :
    (∑ l ∈ physicalLevelMultipliers c hn.ne' hm.ne' hd,
      levelKloostermanCoefficient l c n m *
        φ (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ)))) =
      ordinaryPhysicalGeometricSum (c : ℕ) hn.ne' hm.ne' hd φ := by
  classical
  rw [physicalLevelMultipliers, Finset.sum_map]
  unfold ordinaryPhysicalGeometricSum
  apply Finset.sum_congr rfl
  intro q hq
  change levelKloostermanCoefficient ((levelModulusEquiv c).symm q) c n m * _ =
    levelOrdinaryGeometricTerm q n m φ
  have he := levelModulusEquiv_geometricTerm c ((levelModulusEquiv c).symm q) hn hm φ
  simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using he

end
end Erdos287.SpectralProbe
