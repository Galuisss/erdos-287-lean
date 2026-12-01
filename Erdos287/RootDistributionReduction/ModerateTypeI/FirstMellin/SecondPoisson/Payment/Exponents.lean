module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Erdos287.PairPrimeMoment

noncomputable section

def typeISecondPaymentTau : ℝ := 1 / 20000000000

def typeISecondPaymentSigma (θ ξ : ℝ) : ℝ :=
  2917 / 10000 + (11 / 50) * (ξ - (1 / 2 - θ - typeISecondPaymentTau))

structure TypeISecondPaymentRegion (θ ξ ρ m : ℝ) : Prop where
  theta_nonneg : 0 ≤ θ
  theta_le : θ ≤ 1 / 1600
  xi_lower : 1 / 2 - θ - typeISecondPaymentTau ≤ ξ
  xi_upper : ξ ≤ 27 / 50
  rho_upper : ρ ≤ 27 / 50 - (typeISecondPaymentSigma θ ξ - 3 * θ - typeISecondPaymentTau)
  m_lower : typeISecondPaymentSigma θ ξ ≤ m

def typeISecondPaymentRegularExponent (θ ξ ρ m : ℝ) : ℝ :=
  8 * θ + 4 * ρ + (ξ - ρ) - 1 - m

def typeISecondPaymentSwitchedExponent (θ ξ ρ m : ℝ) : ℝ :=
  typeISecondPaymentRegularExponent θ ξ ρ m +
    (7 / 32) * (2 * (ξ - ρ) + 2 * ρ - (31 / 16) * (θ + 2 * ρ))

theorem typeISecondPayment_exponent_margin {θ ξ ρ m : ℝ}
    (hc : TypeISecondPaymentRegion θ ξ ρ m) :
    typeISecondPaymentRegularExponent θ ξ ρ m ≤ -(3 / 100 : ℝ) ∧
      typeISecondPaymentSwitchedExponent θ ξ ρ m ≤ -(1 / 2500 : ℝ) := by
  have hθ0 := hc.theta_nonneg
  have hθ1 := hc.theta_le
  have hξ0 := hc.xi_lower
  have hξ1 := hc.xi_upper
  have hρ := hc.rho_upper
  have hm := hc.m_lower
  constructor <;>
    dsimp [typeISecondPaymentRegularExponent, typeISecondPaymentSwitchedExponent,
      typeISecondPaymentSigma, typeISecondPaymentTau] at * <;> linarith

theorem typeISecondPayment_short_margin {θ ξ s m : ℝ}
    (hθ : 0 ≤ θ)
    (hs : s ≤ typeISecondPaymentSigma θ ξ - 3 * θ - typeISecondPaymentTau)
    (hm : typeISecondPaymentSigma θ ξ ≤ m) :
    2 * θ + s - m ≤ -typeISecondPaymentTau := by linarith

end

end Erdos287.PairPrimeMoment
