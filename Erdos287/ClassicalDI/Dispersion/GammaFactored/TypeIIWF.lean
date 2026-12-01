import Erdos287.ClassicalDI.Dispersion.GammaFactored.PhysicalLengths
import Erdos287.ClassicalDI.Dispersion.GammaFactored.SplitData

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def wfShortScale (c : ℕ) : ℝ := (2 : ℝ) ^ c

def wfMainScale (mainBlock c : ℕ) : ℝ := (2 : ℝ) ^ mainBlock / wfShortScale c

def wfRho (x : ℝ) (mainBlock c : ℕ) : ℝ := scaleExponent x (wfMainScale mainBlock c)

theorem wfShortScale_pos (c : ℕ) : 0 < wfShortScale c := by unfold wfShortScale; positivity

theorem wfMainScale_pos (mainBlock c : ℕ) : 0 < wfMainScale mainBlock c :=
  div_pos (by positivity) (wfShortScale_pos c)

theorem wfMainScale_mul_short (mainBlock c : ℕ) :
    wfMainScale mainBlock c * wfShortScale c = (2 : ℝ) ^ mainBlock :=
  div_mul_cancel₀ _ (wfShortScale_pos c).ne'

theorem wfRho_powers {x : ℝ} (hx : 1 < x) (mainBlock c : ℕ) :
    x ^ wfRho x mainBlock c = wfMainScale mainBlock c ∧
      x ^ (dyadicLabelExponent x mainBlock - wfRho x mainBlock c) = wfShortScale c := by
  have hfirst : x ^ wfRho x mainBlock c = wfMainScale mainBlock c :=
    rpow_scaleExponent hx (wfMainScale_pos mainBlock c)
  refine ⟨hfirst, ?_⟩
  rw [Real.rpow_sub (zero_lt_one.trans hx), rpow_dyadicLabelExponent hx, hfirst, wfMainScale]
  field_simp

theorem typeII_nu_lower {θ ξ ν : ℝ} (h : Block θ ξ)
    (hν : 1 - 3 * σ θ ξ - Payment.dyadicSlack ≤ ν) : 19 / 250 ≤ ν := by
  rcases h with ⟨hθ0, hθ1, hξ0, hξ1⟩
  dsimp [σ, δ, τ, b, Payment.dyadicSlack] at *
  linarith

theorem typeII_short_exponent_lower {θ ξ ν ρ : ℝ} (h : Payment.TypeIIRegion θ ξ ν ρ) :
    1 / 15 ≤ ξ - ρ := by
  rcases h with ⟨⟨hθ0, hθ1, hξ0, hξ1⟩, hν0, hν1, hρ0, hρ1⟩
  dsimp [σ, δ, τ, b, Payment.dyadicSlack] at *
  linarith

theorem typeII_region_of_wf_bounds {x θ ξ ν : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (h : Block θ ξ)
    (hν0 : 1 - 3 * σ θ ξ - Payment.dyadicSlack ≤ ν)
    (hν1 : ν ≤ 1 / 4 + Payment.dyadicSlack) (mainBlock c : ℕ)
    (hξ : ξ = dyadicLabelExponent x mainBlock)
    (hS : wfShortScale c ≤ x ^ (ν - τ))
    (hR : wfMainScale mainBlock c ≤ 2 * x ^ (b - ν + τ)) :
    Payment.TypeIIRegion θ ξ ν (wfRho x mainBlock c) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)
  have hp := wfRho_powers hx1 mainBlock c
  have hlo : ξ - wfRho x mainBlock c ≤ ν - τ := by
    apply (Real.rpow_le_rpow_left_iff hx1).mp
    simpa only [hξ, hp.2] using hS
  have h2 : (2 : ℝ) ≤ x ^ Payment.dyadicSlack :=
    (by norm_num : (2 : ℝ) ≤ 1024).trans (thousand_le_slack_power hx)
  have hhi : wfRho x mainBlock c ≤ b - ν + τ + Payment.dyadicSlack := by
    apply (Real.rpow_le_rpow_left_iff hx1).mp
    calc
      _ = wfMainScale mainBlock c := hp.1
      _ ≤ 2 * x ^ (b - ν + τ) := hR
      _ ≤ x ^ Payment.dyadicSlack * x ^ (b - ν + τ) :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _)
      _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring
  exact ⟨h, hν0, hν1, by have := (by norm_num [Payment.dyadicSlack] : (0 : ℝ) ≤ Payment.dyadicSlack); linarith, hhi⟩

theorem wfShortScale_ge_hundred {x θ ξ ν : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (mainBlock c : ℕ)
    (hξ : ξ = dyadicLabelExponent x mainBlock)
    (h : Payment.TypeIIRegion θ ξ ν (wfRho x mainBlock c)) :
    100 ≤ wfShortScale c := by
  have hx1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)
  have he := typeII_short_exponent_lower h
  have hp := (wfRho_powers hx1 mainBlock c).2
  rw [← hξ] at hp
  calc
    _ ≤ x ^ (1 / (10 : ℝ) ^ 18) := hundred_le_omega_power hx
    _ ≤ x ^ (1 / 15 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
    _ ≤ x ^ (ξ - wfRho x mainBlock c) := Real.rpow_le_rpow_of_exponent_le hx1.le he
    _ = _ := hp

theorem wfShortScale_le_of_active_g {x ν : ℝ} {w : ArithmeticFunction ℂ}
    (f : SplitData x (ν - τ) w) {c s : ℕ}
    (hs : s ∈ Ico (2 ^ c) (2 * 2 ^ c)) (hg : f.short s ≠ 0) :
    wfShortScale c ≤ x ^ (ν - τ) :=
  (show wfShortScale c ≤ s by unfold wfShortScale; exact_mod_cast (mem_Ico.mp hs).1).trans (f.short_support s hg)

theorem wfMainScale_le_of_active_f {x ν : ℝ} {w : ArithmeticFunction ℂ}
    (f : SplitData x (ν - τ) w) {mainBlock c r : ℕ}
    (hband : wfMainScale mainBlock c ≤ 2 * (r : ℝ)) (hr : f.long r ≠ 0) :
    wfMainScale mainBlock c ≤ 2 * x ^ (b - ν + τ) := by
  apply hband.trans
  convert mul_le_mul_of_nonneg_left (f.long_support r hr) (by norm_num : (0 : ℝ) ≤ 2) using 1
  congr 2
  ring

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
