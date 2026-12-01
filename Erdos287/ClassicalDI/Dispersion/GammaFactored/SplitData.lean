import Erdos287.ClassicalDI.FactorableUpper.ClassicalSplit

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Erdos287.PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

structure SplitData (x s : ℝ) (w : ArithmeticFunction ℂ) where
  long : ArithmeticFunction ℂ
  short : ArithmeticFunction ℂ
  factorization : w = long * short
  long_support : ∀ r, long r ≠ 0 → (r : ℝ) ≤ x ^ (b - s)
  short_support : ∀ r, short r ≠ 0 → (r : ℝ) ≤ x ^ s
  long_norm : ∀ r, ‖long r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)
  short_norm : ∀ r, ‖short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)

def actualGammaSplit {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    [NeZero (Erdos287.FactorableUpper.codeModulus N)]
    (u : Erdos287.FactorableUpper.RosserFourierIndex N) (x s : ℝ) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18)) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 3) :
    SplitData x s (SieveModel.actualRhoFamilyWeight A e N hN L R u) := by
  apply Classical.choice
  obtain ⟨f, g, hfg, hf, hg, hfn, hgn⟩ := ClassicalDI.FactorableUpper.classical_split
    (SieveModel.actualRhoFamilyWeight A e N hN L R u) hN hNx hxN hs0 hs1
    (SieveModel.actualRhoFamilyWeight_wellFactorable A e N hN L R u)
  exact ⟨⟨f, g, hfg, hf, hg, hfn, hgn⟩⟩

theorem typeI_split_exponent {θ ξ : ℝ} (h : Block θ ξ) :
    0 ≤ σ θ ξ - 3 * θ - τ ∧ σ θ ξ - 3 * θ - τ ≤ 1 / 3 := by
  rcases h with ⟨hθ0, hθ1, hξ0, hξ1⟩
  dsimp [σ, δ, τ, b] at *
  constructor <;> linarith

 theorem factor_scale_exponent_bounds {x ξ ρ s r short : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hr : x ^ ρ ≤ r) (hr' : r ≤ 2 * x ^ ρ) (hr0 : 0 ≤ r)
    (hs0 : 0 ≤ short) (hq : x ^ ξ ≤ r * short)
    (hs : short ≤ x ^ s) (hf : r ≤ x ^ (b - s)) :
    ξ - s - Payment.dyadicSlack ≤ ρ ∧ ρ ≤ b - s := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)
  have h2 : (2 : ℝ) ≤ x ^ Payment.dyadicSlack :=
    ((by norm_num : (2 : ℝ) ≤ 100).trans (hundred_le_omega_power hx)).trans
      (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num [Payment.dyadicSlack]))
  have hpow : x ^ ξ ≤ x ^ (ρ + s + Payment.dyadicSlack) := by
    calc
      _ ≤ r * short := hq
      _ ≤ (2 * x ^ ρ) * x ^ s := mul_le_mul hr' hs hs0 (by positivity)
      _ ≤ (x ^ Payment.dyadicSlack * x ^ ρ) * x ^ s := by gcongr
      _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
  have hlo := (Real.rpow_le_rpow_left_iff hx1).mp hpow
  exact ⟨by linarith only [hlo], (Real.rpow_le_rpow_left_iff hx1).mp (hr.trans hf)⟩

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
