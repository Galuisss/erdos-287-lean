import Erdos287.ClassicalDI.MellinBudget.ColumnTransport
import Erdos287.DIMellin.Columns

namespace Erdos287.ClassicalDI.MellinBudget

noncomputable section

open Finset SpectralProbe DIBilinear DIMellin

theorem natCarrier_frequencyWindow {P : ℝ} (hP : 0 < P) :
    natCarrier (frequencyWindow P) = Icc (⌈P⌉ : ℤ) (⌊2 * P⌋ : ℤ) := by
  classical
  ext n
  constructor
  · intro hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    have hb := frequencyWindow_bounds hP.le hm
    exact mem_Icc.mpr
      ⟨Int.ceil_le.mpr (by exact_mod_cast hb.1),
        Int.le_floor.mpr (by exact_mod_cast hb.2)⟩
  · intro hn
    have hlo : P ≤ (n : ℝ) := Int.ceil_le.mp (mem_Icc.mp hn).1
    have hhi : (n : ℝ) ≤ 2 * P := Int.le_floor.mp (mem_Icc.mp hn).2
    have hnpos : 0 < n := by exact_mod_cast hP.trans_le hlo
    have he : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hnpos.le
    have heR : (n.toNat : ℝ) = n := by exact_mod_cast he
    apply mem_image.mpr
    refine ⟨n.toNat, ?_, he⟩
    change n.toNat ∈ naturalDyadicWindow P
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
    · exact Nat.le_floor (heR.le.trans hhi)
    · exact hlo.trans_eq heR.symm

theorem frequencyWindow_isInterval {P : ℝ} (hP : 0 < P) :
    IntervalMean.IsInterval (natCarrier (frequencyWindow P)) :=
  ⟨⌈P⌉, ⌊2 * P⌋, natCarrier_frequencyWindow hP⟩

theorem frequencyWindow_inWindow {P : ℝ} (hP : 0 < P) :
    IntervalMean.InWindow (natCarrier (frequencyWindow P)) P := by
  intro n hn
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
  have hb := frequencyWindow_bounds hP.le hm
  exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩

end

end Erdos287.ClassicalDI.MellinBudget
