import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.Context
import Erdos287.ClassicalDI.SharedShort.NativeBoxScales

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment Payment Mobius.Transport
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x M : ℝ} {Aux WF : Finset ℕ}
  {hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N} {auxBlock mainBlock S V H Y : ℕ} {beta : ℕ → ℂ}

/-- Actual lengths of the fixed finite source context at its original ideal exponents. -/
structure ContextScales
    (g : Context A e N x M Aux WF hN auxBlock mainBlock S V H Y beta) (θ ξ ν ρ : ℝ) where
  region : TypeIIRegion θ ξ ν ρ
  aux_power : ((2 ^ auxBlock : ℕ) : ℝ) = x ^ θ
  main_quotient_power : (2 : ℝ) ^ mainBlock / S = x ^ ρ
  short_power : (S : ℝ) = x ^ (ξ - ρ)
  raw_short_upper : (V : ℝ) ≤ 256 * x ^ ν
  ideal_short_upper : x ^ ν ≤ 2 * V
  product_upper : M * V ≤ x
  height : (Y : ℝ) ≤ x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) *
    ((x ^ θ) ^ 2 * (x ^ ρ) ^ 2 * x ^ (ξ - ρ) / (x / x ^ ν) + (x ^ θ) ^ 2)

end
end Erdos287.ClassicalDI.SharedShort
