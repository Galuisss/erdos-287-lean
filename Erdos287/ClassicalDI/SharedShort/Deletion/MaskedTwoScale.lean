import Erdos287.ClassicalDI.SharedShort.Deletion.MaskedCount
import Erdos287.RootDistributionReduction.TypeIISharedShort.Retained.MaskedTwoScale

namespace Erdos287.ClassicalDI.SharedShort.Deletion
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean Generic
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
theorem actualShared_submasked_TT_nonzero_two_scale {n : ℕ}
    {A : IntegerTemplate sieveDimension} {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension}
    {N : ℝ} {S T : Finset ℕ} (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ℕ → ArithmeticFunction ℂ)
    (Q : Finset ℕ) (mask : (ℕ × ℕ) → (ℕ × ℕ) → ℕ → ℕ → Prop)
    (maskRoot : ∀ short, Dispersion.ActualDensityRoot A e N S T short → Dispersion.ActualDensityRoot A e N S T short → ℕ → ℕ → Prop)
    (hmask : ∀ short ∈ Q, ∀ i z m v, maskRoot short i z m v → mask i.1.val z.1.val m v)
    (rPhi r : ℕ) {M w : ℝ} (hM : 0 < M) (hw : 0 < w) (L R : ℝ)
    (V : Finset ℕ) (β : ℕ → ℂ) (hV : ∀ v ∈ V, 0 < v) (U : ℕ) (hUpos : 0 < U)
    (hU : ∀ short ∈ Q, ∀ i z : Dispersion.ActualDensityRoot A e N S T short,
      SharedShort.actualPairCarrierRootWeight P hN (f short) i ≠ 0 →
      SharedShort.actualPairCarrierRootWeight P hN (f short) z ≠ 0 →
      Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) ≤ U)
    (K B : ℝ)
    (hphysical : (∑ short ∈ Q, actualSharedBoxPhysicalCount
      (A := A) (e := e) (S := S) (T := T) (short := short) hN (f short) mask V β ⌈5 * M⌉₊) ≤
        K * (4 * M) * B)
    (hdensity : (∑ short ∈ Q, actualSharedBoxPhysicalCount
      (A := A) (e := e) (S := S) (T := T) (short := short) hN (f short) mask V β U) ≤
        K * (U : ℝ) * B) :
    ‖∑ short ∈ Q, ∑' h : ℤ, if h = 0 then 0 else
      typeIISharedPairProductFrequencyFamily (ι := Dispersion.ActualDensityRoot A e N S T short)
        Dispersion.actualDensityModulus Dispersion.actualDensityResidue (SharedShort.actualPairCarrierRootWeight P hN (f short)) V β
        (maskRoot short) rPhi r hM w L R h‖ ≤
      14 * K * M * B := by
  have hcount := actualShared_shared_submasked_TT_nonzero_box_count
    P hN f Q mask maskRoot hmask rPhi r hM hw L R V β hV U hU
  apply hcount.trans
  calc
    _ ≤ K * (4 * M) * B + (10 * M / (U : ℝ)) * (K * (U : ℝ) * B) :=
      add_le_add hphysical (mul_le_mul_of_nonneg_left hdensity
        (div_nonneg (by positivity) (Nat.cast_nonneg U)))
    _ = _ := by
      have hUne : (U : ℝ) ≠ 0 := by exact_mod_cast hUpos.ne'
      field_simp
      <;> ring


end
end Erdos287.ClassicalDI.SharedShort.Deletion
