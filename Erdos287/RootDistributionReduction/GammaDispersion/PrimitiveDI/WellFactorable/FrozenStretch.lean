import Mathlib.Tactic
namespace Erdos287.PairPrimeMoment

theorem sharedShort_frozen_stretch (F g dL dR a₁ b₁ b₂ : ℕ)
    (hF : 0 < F) (hg : 0 < g) (hdL : 0 < dL) (hdR : 0 < dR) (hb₁ : b₁ ≤ g) (hb₂ : b₂ ≤ g) :
    2 ≤ 32 * F * g * dL * dR ∧ 8 * ((F * g / a₁) * dR) ≤ 32 * F * g * dL * dR ∧
      2 * dL ≤ 32 * F * g * dL * dR ∧ 2 * b₁ ≤ 32 * F * g * dL * dR ∧ 2 * b₂ ≤ 32 * F * g * dL * dR := by
  let P := F * g * dL * dR
  have hP : 0 < P := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hF hg) hdL) hdR
  have hgP : g ≤ P := (Nat.le_mul_of_pos_left g hF).trans
    ((Nat.le_mul_of_pos_right (F * g) hdL).trans (Nat.le_mul_of_pos_right (F * g * dL) hdR))
  have hdP : dL ≤ P := (Nat.le_mul_of_pos_left dL (Nat.mul_pos hF hg)).trans (Nat.le_mul_of_pos_right (F * g * dL) hdR)
  have hsP : (F * g / a₁) * dR ≤ P := (Nat.mul_le_mul_right dR (Nat.div_le_self (F * g) a₁)).trans
    (Nat.mul_le_mul_right dR (Nat.le_mul_of_pos_right (F * g) hdL))
  have heq : 32 * F * g * dL * dR = 32 * P := by dsimp only [P]; ring
  rw [heq]
  exact ⟨by omega, Nat.mul_le_mul (by decide : 8 ≤ 32) hsP,
    Nat.mul_le_mul (by decide : 2 ≤ 32) hdP, Nat.mul_le_mul (by decide : 2 ≤ 32) (hb₁.trans hgP),
    Nat.mul_le_mul (by decide : 2 ≤ 32) (hb₂.trans hgP)⟩

end Erdos287.PairPrimeMoment
