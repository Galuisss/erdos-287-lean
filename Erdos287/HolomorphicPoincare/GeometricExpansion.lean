module

public import Erdos287.HolomorphicPoincare.GeometricRow

/-! Complete geometric Fourier trace of the genuine holomorphic Poincaré series. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspMultiplicity
open scoped MatrixGroups ModularForm

lemma rowFourierKernel_shift {N : ℕ} (w n : ℕ) (m : ℤ) (r : PrimitiveRow N)
    (k : ℤ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    rowFourierKernel w n m (shiftRow r k) hy x = rowFourierKernel w n m r hy (x + k) := by
  have hb : modularBottomRow ((matrixOfRow r).val * ModularGroup.T ^ k) = (shiftRow r k).val := by
    rw [modularBottomRow_mul_translation]
    have hh := matrixOfRow_bottomRow r
    have hc := congrArg Prod.fst hh
    have hd := congrArg Prod.snd hh
    change (matrixOfRow r).val 1 0 = r.val.1 at hc
    change (matrixOfRow r).val 1 1 = r.val.2 at hd
    simp only [hc, hd, shiftRow]
  have he : cosetRow (matrixOfRow (shiftRow r k)).val =
      cosetRow ((matrixOfRow r).val * ModularGroup.T ^ k) := by
    simp only [cosetRow, matrixOfRow_bottomRow, hb]
  have hden : denom (ModularGroup.T ^ k : SL(2, ℤ)) (horocyclePoint x y hy) = 1 := by
    rw [ModularGroup.denom_apply]
    simp [ModularGroup.coe_T_zpow]
  unfold rowFourierKernel
  rw [slash_seed_eq_of_cosetRow_eq w n he, SlashAction.slash_mul,
    ModularForm.SL_slash_apply, hden, one_zpow, mul_one,
    modular_T_zpow_smul, ← horocyclePoint_add_int, phase_add_int]

lemma hasSum_shifted_fourierCoefficient {N w : ℕ} (hw : 1 ≤ w) (n : ℕ) (m : ℤ)
    (r : PrimitiveRow N) (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) :
    HasSum
      (fun k : ℤ => fourierCoefficient
        (seed n ∣[((2 * w : ℕ) : ℤ)] (matrixOfRow (shiftRow r k)).val) m hy)
      (∫ x : ℝ, rowFourierKernel w n m r hy x) := by
  have hh := (rowFourierKernel_integrable hw n m r hc hy).hasSum_intervalIntegral_comp_add_int
  have he : (fun k : ℤ => ∫ x in (0 : ℝ)..1, rowFourierKernel w n m r hy (x + k)) =
      fun k : ℤ => fourierCoefficient
        (seed n ∣[((2 * w : ℕ) : ℤ)] (matrixOfRow (shiftRow r k)).val) m hy := by
    funext k
    unfold fourierCoefficient
    congr 1
    funext x
    exact (rowFourierKernel_shift w n m r k hy x).symm
  rwa [he] at hh

lemma fourierCoefficient_series_bottomRows {N w : ℕ} (hw : 2 ≤ w) (n : ℕ) (m : ℤ)
    {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (series N w n) m hy =
      ∑' r : PrimitiveRow N,
        fourierCoefficient (seed n ∣[((2 * w : ℕ) : ℤ)] (matrixOfRow r).val) m hy := by
  rw [fourierCoefficient_series hw n m hy]
  exact ((primitiveRowEquiv N).symm.tsum_eq
    (fun q => fourierCoefficient (term w n q) m hy)).symm

/-- Every nonidentity bottom row and every integer translate is present in this geometric trace.
Absolute convergence supplies the full infinite reindexing. -/
theorem fourierCoefficient_series_geometric {N w : ℕ} (hw : 2 ≤ w) (n : ℕ) (m : ℤ)
    {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (series N w n) m hy =
      (if m = (n : ℤ) then (Real.exp (-2 * Real.pi * n * y) : ℂ) else 0) +
        ∑' q : Modulus N, kloostermanSum q.val m n *
          ∫ t : ℝ, geometricKernel w n m (q.val : ℝ)
            (by exact_mod_cast NeZero.ne q.val) hy t := by
  classical
  let F : PrimitiveRow N → ℂ := fun r =>
    fourierCoefficient (seed n ∣[((2 * w : ℕ) : ℤ)] (matrixOfRow r).val) m hy
  have hF : Summable F := by
    exact ((primitiveRowEquiv N).symm.summable_iff).mpr
      (summable_fourierCoefficient_term hw n m hy)
  have hparam : Summable (fun v : RowParameters N => F (parameterRow v)) :=
    hF.comp_injective parameterRow_injective
  have hsplit : (∑' r : PrimitiveRow N, F r) = F (identityRow N) +
      ∑' v : RowParameters N, F (parameterRow v) := by
    have hh := hF.sum_add_tsum_subtype_compl ({identityRow N} : Finset (PrimitiveRow N))
    simp only [Finset.sum_singleton] at hh
    rw [← hh]
    congr 1
    calc
      (∑' r : {r : PrimitiveRow N // r ∉ ({identityRow N} : Finset (PrimitiveRow N))}, F r.val) =
          ∑' r : PositivePrimitiveRow N, F r.val :=
        ((positiveComplementEquiv N).symm.tsum_eq (fun r => F r.val)).symm
      _ = ∑' v : RowParameters N, F (parameterRow v) :=
        ((rowDecompositionEquiv N).tsum_eq (fun r => F r.val)).symm
  have hdiag : F (identityRow N) =
      if m = (n : ℤ) then (Real.exp (-2 * Real.pi * n * y) : ℂ) else 0 := by
    have he : (seed n ∣[((2 * w : ℕ) : ℤ)] (matrixOfRow (identityRow N)).val) = seed n := by
      have hcos : mkCoset (matrixOfRow (identityRow N)) = identityCoset N :=
        (primitiveRowEquiv N).symm_apply_apply (identityCoset N)
      have hh := congrArg (term w n) hcos
      simpa only [term_mk, identityCoset, Subgroup.coe_one, SlashAction.slash_one] using hh
    change fourierCoefficient _ m hy = _
    rw [he]
    have hseed : seed n = MaassPoincare.seed n
        (fun t => (Real.exp (-2 * Real.pi * n * t) : ℂ)) := funext (seed_eq_maass n)
    rw [hseed]
    exact integral_seed_phase n m _ hy
  have hblock (q : Modulus N) :
      (∑' p : (ZMod q.val)ˣ × ℤ, F (parameterRow ⟨q, p⟩)) =
      kloostermanSum q.val m n * ∫ t : ℝ, geometricKernel w n m (q.val : ℝ)
        (by exact_mod_cast NeZero.ne q.val) hy t := by
    have hq := hparam.sigma_factor q
    calc
      _ = ∑ u : (ZMod q.val)ˣ, ∫ x : ℝ, rowFourierKernel w n m
          (rowOfUnit q.val q.property.2 u) hy x := by
        rw [hq.tsum_prod, tsum_fintype]
        apply Finset.sum_congr rfl
        intro u hu
        have hc : 0 < (rowOfUnit q.val q.property.2 u).val.1 := by
          rw [rowOfUnit_first]
          exact_mod_cast q.property.1
        exact (hasSum_shifted_fourierCoefficient (by omega) n m _ hc hy).tsum_eq
      _ = _ := sum_rowOfUnit_integral q.val q.property.2 w n m hy
  rw [fourierCoefficient_series_bottomRows hw n m hy]
  change (∑' r : PrimitiveRow N, F r) = _
  rw [hsplit, hdiag, hparam.tsum_sigma]
  congr 1
  exact tsum_congr hblock

end

end Erdos287.HolomorphicPoincare
