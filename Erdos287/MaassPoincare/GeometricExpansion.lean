module

public import Erdos287.MaassPoincare.RowDecomposition

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups

noncomputable section

def identityRow (N : ℕ) : PrimitiveRow N := primitiveRowEquiv N (identityCoset N)

@[simp] lemma identityRow_first (N : ℕ) : (identityRow N).val.1 = 0 := by
  change (row (identityCoset N)).1 = 0
  rw [row_identityCoset]

lemma seed_identityRow (N : ℕ) (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    seed n φ ((matrixOfRow (identityRow N)).val • z) = seed n φ z := by
  have he : mkCoset (matrixOfRow (identityRow N)) = identityCoset N :=
    (primitiveRowEquiv N).symm_apply_apply (identityCoset N)
  have hh := congrArg (fun q => term n φ q z) he
  change seed n φ ((matrixOfRow (identityRow N)).val • z) = seed n φ ((1 : SL(2, ℤ)) • z) at hh
  simpa only [one_smul] using hh

lemma primitiveRow_ne_identity_iff {N : ℕ} (r : PrimitiveRow N) :
    r ≠ identityRow N ↔ 0 < r.val.1 := by
  constructor
  · intro hne
    have hn := r.property.2.1.first_nonneg
    by_contra h
    have hc : r.val.1 = 0 := by omega
    apply hne
    apply (primitiveRowEquiv N).symm.injective
    have hi : (primitiveRowEquiv N).symm (identityRow N) = identityCoset N :=
      (primitiveRowEquiv N).symm_apply_apply _
    rw [hi]
    apply (eq_identityCoset_iff _).2
    change (cosetRow (matrixOfRow r).val).1 = 0
    rw [matrixOfRow_cosetRow]
    exact hc
  · intro hc he
    have hh := congrArg (fun t : PrimitiveRow N => t.val.1) he
    rw [identityRow_first] at hh
    omega

/-- The complement of the identity row is exactly the positive-bottom-left row set. -/
def positiveComplementEquiv (N : ℕ) :
    {r : PrimitiveRow N // r ∉ ({identityRow N} : Finset (PrimitiveRow N))} ≃ PositivePrimitiveRow N :=
  Equiv.subtypeEquivRight (fun r => by
    simp only [Finset.mem_singleton]
    exact primitiveRow_ne_identity_iff r)

/-- The complete geometric Fourier–Kloosterman expansion of the actual weight-zero Poincaré series.
Every term is built from the true `Γ₀(N)` action, and the cutoff closes all reindexing and unfolding. -/
lemma fourierCoefficient_series_geometric {N : ℕ} (hN : 0 < N) (n m : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (series N n φ) m hy =
      (if m = n then φ y else 0) +
        ∑' q : Modulus N,
          kloostermanSum q.val m n * ∫ t : ℝ, geometricFourierKernel n m φ (q.val : ℝ)
            (by exact_mod_cast NeZero.ne q.val) hy t := by
  classical
  let F : PrimitiveRow N → ℂ := fun r =>
    fourierCoefficient (fun z => seed n φ ((matrixOfRow r).val • z)) m hy
  have hF : Summable F := summable_of_hasFiniteSupport
    (fourierCoefficient_rows_hasFiniteSupport hN n m φ hb hcut hy)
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
  have hdiag : F (identityRow N) = if m = n then φ y else 0 := by
    change fourierCoefficient (fun z => seed n φ ((matrixOfRow (identityRow N)).val • z)) m hy = _
    have he : (fun z => seed n φ ((matrixOfRow (identityRow N)).val • z)) = seed n φ :=
      funext (seed_identityRow N n φ)
    rw [he]
    exact integral_seed_phase n m φ hy
  have hblock (q : Modulus N) :
      (∑' p : (ZMod q.val)ˣ × ℤ, F (parameterRow ⟨q, p⟩)) =
      kloostermanSum q.val m n * ∫ t : ℝ, geometricFourierKernel n m φ (q.val : ℝ)
        (by exact_mod_cast NeZero.ne q.val) hy t := by
    have hq := hparam.sigma_factor q
    calc
      (∑' p : (ZMod q.val)ˣ × ℤ, F (parameterRow ⟨q, p⟩)) =
          ∑ u : (ZMod q.val)ˣ, ∫ x : ℝ, rowFourierKernel n m φ (rowOfUnit q.val q.property.2 u) hy x := by
        rw [hq.tsum_prod, tsum_fintype]
        apply Finset.sum_congr rfl
        intro u hu
        have hc : 0 < (rowOfUnit q.val q.property.2 u).val.1 := by
          rw [rowOfUnit_first]
          exact_mod_cast q.property.1
        exact (hasSum_shifted_fourierCoefficient n m hφ hb hcut _ hc hy).tsum_eq
      _ = kloostermanSum q.val m n * ∫ t : ℝ, geometricFourierKernel n m φ (q.val : ℝ)
          (by exact_mod_cast NeZero.ne q.val) hy t :=
        sum_rowOfUnit_integral q.val q.property.2 n m φ hy
  rw [fourierCoefficient_series_bottomRows hN n m hφ hb hcut hy]
  change (∑' r : PrimitiveRow N, F r) = _
  rw [hsplit, hdiag, hparam.tsum_sigma]
  congr 1
  exact tsum_congr hblock

end

end Erdos287.MaassPoincare
