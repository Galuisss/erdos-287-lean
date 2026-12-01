import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GammaDyadicSupport
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GammaJointPrincipalBound

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem typeIFirst_hb_profile_window (X Y block : ℕ) (hX : 0 < X)
    (hb : block ∈ dyadicSlices (Ioc X Y)) :
    0 < hbWindowLower X block ∧ 0 < hbWindowUpper Y block ∧
      hbWindowLower X block ≤ hbWindowUpper Y block ∧
      hbWindowUpper Y block ≤ 4 * hbWindowLower X block ∧ hbWindowUpper Y block ≤ 2 * Y := by
  classical
  obtain ⟨m, hm, he⟩ := mem_image.mp hb
  have hslice : m ∈ dyadicSlice (Ioc X Y) block := mem_filter.mpr ⟨hm, he⟩
  have hnon := hbWindow_nonempty_bounds hslice
  have hlo : X ≤ hbWindowLower X block := le_max_left _ _
  have hp : 2 ^ block - 1 ≤ hbWindowLower X block := le_max_right _ _
  have hup : hbWindowUpper Y block ≤ 2 ^ (block + 1) - 1 := min_le_right _ _
  have huY : hbWindowUpper Y block ≤ Y := min_le_left _ _
  have hpow := Nat.two_pow_pos block
  rw [pow_succ] at hup
  exact ⟨hX.trans_le hlo, (hX.trans_le hlo).trans_le hnon, hnon, by omega, by omega⟩

end

end Erdos287.PairPrimeMoment
