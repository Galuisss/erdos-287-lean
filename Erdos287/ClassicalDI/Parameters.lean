import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! Parameters of the 145-group classical DI route. -/

namespace Erdos287.ClassicalDI

def groupCount : ℕ := 145

/-- A computable power with its arithmetic certificates kept at a symbolic exponent. -/
opaque symbolicTwoPower (e : ℕ) :
    {v : ℕ // v = 2 ^ e ∧ 0 < v ∧ ∀ m, m ≤ e → 2 ^ m ≤ v} :=
  ⟨2 ^ e, rfl, Nat.two_pow_pos e,
    fun _ hm => Nat.pow_le_pow_right (by decide : 0 < 2) hm⟩

def blockSize : ℕ := (symbolicTwoPower 400000000000).val

def sieveDimension : ℕ := groupCount * blockSize

/-- The common closed threshold for every qualified CRT template. -/
def M0 : ℕ := 2 ^ (2 ^ (4096 * sieveDimension ^ 10))

attribute [local irreducible] sieveDimension M0

theorem blockSize_eq : blockSize = 2 ^ 400000000000 :=
  (symbolicTwoPower 400000000000).property.1

theorem blockSize_pos : 0 < blockSize :=
  (symbolicTwoPower 400000000000).property.2.1

theorem sieveDimension_pos : 0 < sieveDimension := by
  unfold sieveDimension
  exact Nat.mul_pos (by decide : 0 < groupCount) blockSize_pos

theorem sieveDimension_ge_145 : 145 ≤ sieveDimension := by
  unfold sieveDimension groupCount
  exact Nat.le_mul_of_pos_right _ blockSize_pos

theorem sieveDimension_ge_million : 1000000 ≤ sieveDimension := by
  have hp : 2 ^ 20 ≤ blockSize := by
    exact (symbolicTwoPower 400000000000).property.2.2 20 (by decide)
  have hk : blockSize ≤ sieveDimension := by
    unfold sieveDimension
    exact Nat.le_mul_of_pos_left _ (by decide : 0 < groupCount)
  exact (by norm_num : 1000000 ≤ 2 ^ 20).trans (hp.trans hk)

noncomputable section

abbrev b : ℝ := 673 / 1250
abbrev bs : ℝ := 10767 / 20000
abbrev δ : ℝ := 1 / 1000000
abbrev τ : ℝ := 1 / 10000000
abbrev momentError : ℝ := 1 / 100000
abbrev momentEta : ℝ := 1 / 10000000
abbrev spectralLoss : ℝ := 1 / 1000000000000000

abbrev σ (θ ξ : ℝ) : ℝ :=
  2917 / 10000 + 52 / 125 * (ξ - (1 / 2 - θ - τ))

end

end Erdos287.ClassicalDI
