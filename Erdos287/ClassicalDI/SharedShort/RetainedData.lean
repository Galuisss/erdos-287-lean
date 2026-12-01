import Erdos287.ClassicalDI.SharedShort.ContextScales
import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.PhysicalData
import Erdos287.ClassicalDI.SharedShort.Mobius.Remainder.All
import Erdos287.ClassicalDI.SharedShort.FirstTail.All

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment Payment Mobius.Transport
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def retainedFrequencyBudget {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (auxBlock mainBlock shortBlock : ℕ) : ℝ :=
  (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * (2 * (2 : ℝ) ^ shortBlock) *
    (2 * (2 : ℝ) ^ auxBlock) ^ 2 *
      (2 * ((2 : ℝ) ^ mainBlock / (2 : ℝ) ^ shortBlock)) ^ 2

def retainedFrequencyIndex {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (auxBlock mainBlock longBlock shortBlock : ℕ) : ℕ :=
  ⌊typeIISharedFrequencyHeight N ((2 : ℝ) ^ longBlock)
    (retainedFrequencyBudget A e auxBlock mainBlock shortBlock)⌋₊

/-- Actual raw HB/WF support and geometry for the retained original root family. -/
structure RetainedSourceData {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N x : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock longBlock shortHBBlock shortWFBlock HU Hj : ℕ)
    (box : Fin (HeathBrown.factors HU Hj).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU Hj).length))
    (Aux WF : Finset ℕ) (f : ArithmeticFunction ℂ) (Yphysical : ℕ) (L R θ ξ ν ρ : ℝ) where
  sourceHeight : ℕ
  context : Context A e N x ((2 : ℝ) ^ longBlock) Aux WF hN auxBlock mainBlock
    (2 ^ shortWFBlock) (2 ^ shortHBBlock)
    (retainedFrequencyIndex A e N auxBlock mainBlock longBlock shortWFBlock) sourceHeight
    (hbRawShortColumn HU Hj shortHBBlock box selection)
  ideal : ContextScales context θ ξ ν ρ
  lengths : HB.CellLengths N x Yphysical HU Hj longBlock shortHBBlock box selection
  N_close : x ≤ N ^ (1 + 2 * IntervalMean.v)
  f_norm : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)
  aux_support : Aux ⊆ dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock
  wf_support : WF ⊆ typeIWFCarrier N
  main_N : ∀ p ∈ Native.actualSharedPairCarrier A e N hN auxBlock mainBlock,
    (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ)
  first_aux_N : 2 * (2 : ℝ) ^ auxBlock ≤ N ^ (1 / 10 : ℝ)
  first_main_N : 2 * ((2 : ℝ) ^ mainBlock / (2 : ℝ) ^ shortWFBlock) ≤ N ^ (1 / 2 : ℝ)
  first_short_N : 2 * (2 : ℝ) ^ shortWFBlock ≤ N ^ (1 / 2 : ℝ)
  physical_pos : 0 < Yphysical
  left_pos : 0 < L
  right_pos : 0 < R
  window_order : L ≤ R
  window_ratio : R ≤ 4 * L
  window_cap : R ≤ 2 * Yphysical
  modulusBlock : ℕ
  short_eight : 8 ≤ (2 : ℝ) ^ shortWFBlock
  cross_long : (2 : ℝ) ^ shortHBBlock ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ (longBlock + 2)
  cross_modulus : (2 : ℝ) ^ shortHBBlock ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ modulusBlock
  short_below_hb : (2 : ℝ) ^ shortWFBlock ≤ (2 : ℝ) ^ shortHBBlock
  separation : N ^ AffineDivisorMean.b5Tau / 16 ≤ (2 : ℝ) ^ shortHBBlock / (2 : ℝ) ^ shortWFBlock
  long_product : (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ (longBlock + 2)) *
    (2 : ℝ) ^ (shortHBBlock + 1) ≤ N ^ (2 : ℕ)
  modulus_product : (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ modulusBlock) *
    (2 : ℝ) ^ (shortHBBlock + 1) ≤ N ^ (2 : ℕ)
  slope_below_short : A.primeSlopes (e (.inl 1)) ≤ 2 ^ shortHBBlock
  active_period : ∀ s ∈ Ico (2 ^ shortWFBlock) (2 ^ (shortWFBlock + 1)),
    ∀ i z : Dispersion.ActualDensityRoot A e N Aux WF s,
      actualPairCarrierRootWeight (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock) hN f i ≠ 0 →
      actualPairCarrierRootWeight (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock) hN f z ≠ 0 →
      Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) ≤ 2 ^ modulusBlock

namespace RetainedSourceData
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x : ℝ}
  {hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N}
  {auxBlock mainBlock longBlock shortHBBlock shortWFBlock HU Hj : ℕ}
  {box : Fin (HeathBrown.factors HU Hj).length → ℕ}
  {selection : Finset (Fin (HeathBrown.factors HU Hj).length)}
  {Aux WF : Finset ℕ} {f : ArithmeticFunction ℂ} {Yphysical : ℕ} {L R θ ξ ν ρ : ℝ}

/-- Literal original retained unit-square root family on the original canonical HB carrier. -/
def source (g : RetainedSourceData A e N x hN auxBlock mainBlock longBlock shortHBBlock shortWFBlock
    HU Hj box selection Aux WF f Yphysical L R θ ξ ν ρ) : ℂ :=
  actualRootFamily (A := A) (e := e) (Aux := Aux) (WF := WF)
    (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock) hN (fun s => coprimeWFFactor f s)
    (Ico (2 ^ shortWFBlock) (2 ^ (shortWFBlock + 1)))
    (Icc 1 ⌊2 * (2 : ℝ) ^ shortHBBlock⌋₊) (hbRawShortColumn HU Hj shortHBBlock box selection)
    (actualRetainedMask (fun _ _ _ _ _ => True) (overlapCutoff x) (Deletion.shortGcdCutoff x))
    DICutoff.order DICutoff.order (show 0 < (2 : ℝ) ^ longBlock by positivity)
    (typeILongWidth N Yphysical) L R

/-- The exact finite-Möbius main family on the original dyadic HB annulus. -/
def cutoff (g : RetainedSourceData A e N x hN auxBlock mainBlock longBlock shortHBBlock shortWFBlock
    HU Hj box selection Aux WF f Yphysical L R θ ξ ν ρ) : ℂ :=
  Mobius.actualCutoffFamily (A := A) (e := e) (Aux := Aux) (WF := WF)
    (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock) hN f
    (Ico (2 ^ shortWFBlock) (2 ^ (shortWFBlock + 1)))
    (Ico (2 ^ shortHBBlock) (2 ^ (shortHBBlock + 1))) (hbRawShortColumn HU Hj shortHBBlock box selection)
    ⌈Deletion.shortGcdCutoff x⌉₊
    (actualRetainedMask (fun _ _ _ _ _ => True) (overlapCutoff x) (Deletion.shortGcdCutoff x))
    DICutoff.order DICutoff.order (show 0 < (2 : ℝ) ^ longBlock by positivity)
    (typeILongWidth N Yphysical) L R

/-- The retained source budget keeps the actual Möbius remainder alongside the spectral term. -/
def budget (g : RetainedSourceData A e N x hN auxBlock mainBlock longBlock shortHBBlock shortWFBlock
    HU Hj box selection Aux WF f Yphysical L R θ ξ ν ρ) : Prop :=
  ‖g.source‖ ≤ (x * (2 : ℝ) ^ shortHBBlock / (2 : ℝ) ^ shortWFBlock) * x ^ (-(τ / 4)) +
    (((2 : ℝ) ^ longBlock * ((2 : ℝ) ^ shortHBBlock) ^ 2) / (2 : ℝ) ^ shortWFBlock) *
      Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16)

end RetainedSourceData
end
end Erdos287.ClassicalDI.SharedShort
