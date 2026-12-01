import Erdos287.ClassicalDI.SharedShort.RetainedData
import Erdos287.ClassicalDI.SharedShort.RetainedMasks
import Erdos287.ClassicalDI.SharedShort.Mobius.Ordered
import Erdos287.ClassicalDI.SharedShort.RetainedCost

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment Payment Mobius.Transport
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x : ℝ}
  {hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N}
  {auxBlock mainBlock longBlock shortHBBlock shortWFBlock HU Hj : ℕ}
  {box : Fin (HeathBrown.factors HU Hj).length → ℕ}
  {selection : Finset (Fin (HeathBrown.factors HU Hj).length)}
  {Aux WF : Finset ℕ} {f : ArithmeticFunction ℂ} {Yphysical : ℕ} {L R θ ξ ν ρ : ℝ}

namespace RetainedSourceData

def orderedMain (g : RetainedSourceData A e N x hN auxBlock mainBlock longBlock shortHBBlock shortWFBlock
    HU Hj box selection Aux WF f Yphysical L R θ ξ ν ρ) : ℂ :=
  Mobius.actualOrderedCutoffFamily
    (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock) hN f
    (Ico (2 ^ shortWFBlock) (2 ^ (shortWFBlock + 1)))
    (Ico (2 ^ shortHBBlock) (2 ^ (shortHBBlock + 1))) (hbRawShortColumn HU Hj shortHBBlock box selection)
    ⌈Deletion.shortGcdCutoff x⌉₊ (originalRetainedMask (A := A) (e := e) (N := N) (Aux := Aux) (WF := WF) x)
    DICutoff.order DICutoff.order (show 0 < (2 : ℝ) ^ longBlock by positivity)
    (typeILongWidth N Yphysical) L R

/-- The sharp first tail is paid on the same original Möbius, root, and coefficient family. -/
theorem orderedMain_truncation_M0
    (g : RetainedSourceData A e N x hN auxBlock mainBlock longBlock shortHBBlock shortWFBlock
      HU Hj box selection Aux WF f Yphysical L R θ ξ ν ρ) :
    ‖g.orderedMain - g.context.source f DICutoff.order (typeILongWidth N Yphysical) L R‖ ≤
      ((⌈Deletion.shortGcdCutoff x⌉₊ * ⌈Deletion.shortGcdCutoff x⌉₊ : ℕ) : ℝ) * N ^ (-77 : ℝ) := by
  let P := Native.actualSharedPairCarrier A e N hN auxBlock mainBlock
  let C := Ico (2 ^ shortWFBlock) (2 * (2 ^ shortWFBlock))
  let Ns := Ico (2 ^ shortHBBlock) (2 * (2 ^ shortHBBlock))
  let beta := hbRawShortColumn HU Hj shortHBBlock box selection
  let E := Icc 1 (⌈Deletion.shortGcdCutoff x⌉₊ * ⌈Deletion.shortGcdCutoff x⌉₊)
  let mask := fun ell => orderedContextMask (A := A) (e := e) (N := N) (Aux := Aux) (WF := WF) x ell
  have hM : 0 < (2 : ℝ) ^ longBlock := by positivity
  let F := fun ell => actualRootFamily P hN (fun _ => f) C Ns beta (mask ell)
    DICutoff.order DICutoff.order hM (typeILongWidth N Yphysical) L R
  let FH := fun ell => finiteRawRootSource P hN f C Ns beta (mask ell)
    DICutoff.order DICutoff.order hM (typeILongWidth N Yphysical) L R
      (retainedFrequencyIndex A e N auxBlock mainBlock longBlock shortWFBlock)
  have hC : Ico (2 ^ shortWFBlock) (2 ^ (shortWFBlock + 1)) = C := by
    dsimp only [C]
    rw [pow_succ, Nat.mul_comm]
  have hNs : Ico (2 ^ shortHBBlock) (2 ^ (shortHBBlock + 1)) = Ns := by
    dsimp only [Ns]
    rw [pow_succ, Nat.mul_comm]
  have hmask (ell : ℕ) :
      (fun s (i z : Dispersion.ActualDensityRoot A e N Aux WF s) (m k : ℕ) =>
        ((originalRetainedMask x s i z m k ∧ s.Coprime (Native.actualSharedFixedModulus i z)) ∧
          ell ∣ i.1.val.2 * z.1.val.2 ∧ ell ∣ s) ∧ k < m) = mask ell := by
    funext s i z m k
    exact propext (orderedCutoffMask_eq_context x ell s i z m k)
  have hinf : g.orderedMain = ∑ ell ∈ E, (ArithmeticFunction.moebius ell : ℂ) * F ell := by
    unfold orderedMain Mobius.actualOrderedCutoffFamily
    rw [hC, hNs]
    apply sum_congr rfl
    intro ell hell
    rw [hmask ell]
  have hfin : g.context.source f DICutoff.order (typeILongWidth N Yphysical) L R =
      ∑ ell ∈ E, (ArithmeticFunction.moebius ell : ℂ) * FH ell := rfl
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
  have hAux : Aux ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N hN1).support := by
    intro q hq
    exact (mem_filter.mp (g.aux_support hq)).1
  have hauxCap : ∀ q ∈ Aux, (q : ℝ) ≤ 2 * (2 : ℝ) ^ auxBlock := by
    intro q hq
    have hdy := mem_filter.mp (g.aux_support hq)
    have hq0 := (TypeI.retainedLabelCarrier_bounds e hN1 hdy.1).1
    have hlog : Nat.log 2 q = auxBlock := hdy.2
    have hp := ((Nat.log_eq_iff (Or.inr ⟨by norm_num, hq0.ne'⟩)).mp hlog).2.le
    have hh : (q : ℝ) ≤ ((2 ^ (auxBlock + 1) : ℕ) : ℝ) := by exact_mod_cast hp
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, pow_succ, mul_comm] using hh
  have hPmain : ∀ p ∈ P, (p.1 : ℝ) ≤
      (2 * ((2 : ℝ) ^ mainBlock / (2 : ℝ) ^ shortWFBlock)) * (2 : ℝ) ^ shortWFBlock := by
    intro p hp
    have hi := (mem_Ico.mp (Native.actualSharedBeyondBVPair_main_dyadic hN auxBlock mainBlock p.1 p.2 hp)).2.le
    have hh : (p.1 : ℝ) ≤ ((2 ^ (mainBlock + 1) : ℕ) : ℝ) := by exact_mod_cast hi
    apply hh.trans_eq
    push_cast
    rw [pow_succ]
    field_simp
  have hClo : ∀ s ∈ C, (2 : ℝ) ^ shortWFBlock ≤ (s : ℝ) := by
    intro s hs
    exact_mod_cast (mem_Ico.mp hs).1
  have hCcap : ∀ s ∈ C, 0 < s ∧ (s : ℝ) ≤ 2 * (2 : ℝ) ^ shortWFBlock := by
    intro s hs
    have hh := mem_Ico.mp hs
    refine ⟨(Nat.two_pow_pos _).trans_le hh.1, ?_⟩
    exact_mod_cast hh.2.le
  have hNscap : ∀ v ∈ Ns, 0 < v ∧ (v : ℝ) ≤ N ^ (3 : ℕ) := by
    intro v hv
    have hh := mem_Ico.mp hv
    refine ⟨(Nat.two_pow_pos _).trans_le hh.1, ?_⟩
    have hc : (v : ℝ) ≤ 2 * (2 : ℝ) ^ shortHBBlock := by exact_mod_cast hh.2.le
    exact hc.trans g.lengths.short_N
  have hmn : ∀ m ∈ Ns, ∀ v ∈ Ns,
      (2 : ℝ) ^ longBlock * ((m : ℝ) + v) ≤ 10 * Yphysical := by
    intro m hm v hv
    have hmR : (m : ℝ) ≤ 2 * (2 : ℝ) ^ shortHBBlock := by exact_mod_cast (mem_Ico.mp hm).2.le
    have hvR : (v : ℝ) ≤ 2 * (2 : ℝ) ^ shortHBBlock := by exact_mod_cast (mem_Ico.mp hv).2.le
    have hh := mul_le_mul_of_nonneg_left (show (m : ℝ) + v ≤ 4 * (2 : ℝ) ^ shortHBBlock by linarith)
      (show 0 ≤ (2 : ℝ) ^ longBlock by positivity)
    exact hh.trans (by nlinarith only [g.lengths.mixed_product])
  have ht (ell : ℕ) : ‖F ell - FH ell‖ ≤ N ^ (-77 : ℝ) := by
    have hp := actualRootFamily_truncation_sharp_M0 hN g.context.template_bound P g.main_N
      (fun _ => f) (fun _ => g.f_norm) Aux WF C hAux g.wf_support
      (by positivity : 0 ≤ 2 * (2 : ℝ) ^ auxBlock)
      (by positivity : 0 ≤ 2 * ((2 : ℝ) ^ mainBlock / (2 : ℝ) ^ shortWFBlock))
      (by positivity : 0 ≤ 2 * (2 : ℝ) ^ shortWFBlock)
      g.first_aux_N g.first_main_N g.first_short_N hauxCap
      (by positivity : 0 < (2 : ℝ) ^ shortWFBlock) hPmain hClo hCcap g.lengths.long_one
      (show (2 : ℝ) ^ longBlock ≤ N ^ (3 : ℕ) by nlinarith only [g.lengths.long_N, hM])
      (show (0 : ℝ) < Yphysical by exact_mod_cast g.physical_pos) L R Ns hNscap hmn
      g.lengths.arity HU Hj shortHBBlock box selection g.lengths.factors g.lengths.maximal
      g.lengths.short_upper g.lengths.factor_lower (mask ell)
    simpa only [F, FH, finiteRawRootSource, retainedFrequencyIndex, retainedFrequencyBudget, typeILongWidth] using hp
  rw [hinf, hfin, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ell ∈ E, N ^ (-77 : ℝ) := by
      apply sum_le_sum
      intro ell hell
      rw [← mul_sub, norm_mul]
      exact (mul_le_mul (Mobius.Transport.moebius_norm_le ell) (ht ell) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul _)
    _ = _ := by simp only [E, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

end RetainedSourceData
end
end Erdos287.ClassicalDI.SharedShort
