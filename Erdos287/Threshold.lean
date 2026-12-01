import Mathlib

/-! Explicit constants from the 26-group argument. Keep the powers symbolic. -/

namespace Erdos287

/-- Sieve dimension in the 26-group construction. -/
def sieveDimension : ℕ := 26 * 2 ^ 16000000

/-- Symbolic threshold as a function of the sieve dimension. -/
def thresholdForDimension (k : ℕ) : ℕ := 2 ^ (2 ^ (1024 * k ^ 8))

/-- Explicit lower bound for the largest denominator. -/
def M26 : ℕ := thresholdForDimension sieveDimension

end Erdos287
