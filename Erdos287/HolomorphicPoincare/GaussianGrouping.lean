import Erdos287.HolomorphicPoincare.GaussianGeometry

/-! Exact identification of Gaussian cusp-coset sums with their convergent arithmetic grouping. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Finset
open scoped MatrixGroups ModularForm

lemma sum_zmod_eq_range_complex (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    (∑ u : ZMod q, f u) = ∑ j ∈ range q, f (j : ZMod q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun i _ => congrArg f (ZMod.natCast_zmod_val i).symm)

lemma sum_unit_reciprocal_eq_range (q : ℕ) [NeZero q] (n : ℤ) (f : ℝ → ℂ) (x : ℝ)
    (k : ℤ) :
    (∑ u : (ZMod q)ˣ, Kloosterman.reciprocalPhase q n (u : ZMod q) *
      f ((x + k) + ((u : ZMod q).val : ℝ) / q)) = reciprocalBlock q n f x k := by
  classical
  let W : ZMod q → ℂ := fun u => f ((x + k) + (u.val : ℝ) / q)
  have he : (∑ u : (ZMod q)ˣ, Kloosterman.reciprocalPhase q n (u : ZMod q) * W u) =
      ∑ u : ZMod q, Kloosterman.reciprocalPhase q n u * W u := by
    apply Fintype.sum_of_injective Units.val Units.val_injective
    · intro u hu
      have hn : ¬ IsUnit u := by rintro ⟨v, rfl⟩; exact hu ⟨v, rfl⟩
      simp [Kloosterman.reciprocalPhase, hn]
    · intro u
      rfl
  rw [he, sum_zmod_eq_range_complex]
  unfold reciprocalBlock
  apply Finset.sum_congr rfl
  intro j hj
  dsimp [W]
  rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]

/-- For positive regularization, the true cusp-coset sum and the complete arithmetic grouping are
equal. All infinite permutations are justified by the previously proved absolute convergence. -/
theorem gaussianSeries_eq_grouped {N : ℕ} (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (z : UpperHalfPlane) : gaussianSeries N n ε z = groupedGaussianSeries N n ε z := by
  classical
  let F : PrimitiveRow N → ℂ := fun r => gaussianTerm n ε (mkCoset (matrixOfRow r)) z
  have hF : Summable F := ((primitiveRowEquiv N).symm.summable_iff).mpr
    (summable_gaussianTerm (N := N) n hε z)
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
  have hdiag : F (identityRow N) = seed n z * (Real.exp (-ε / z.im) : ℂ) := by
    have he : mkCoset (matrixOfRow (identityRow N)) = identityCoset N :=
      (primitiveRowEquiv N).symm_apply_apply (identityCoset N)
    dsimp only [F]
    rw [he]
    change gaussianTerm n ε (mkCoset (1 : CongruenceSubgroup.Gamma0 N)) z = _
    simp only [gaussianTerm, term_mk, height_mk, Subgroup.coe_one, one_smul, SlashAction.slash_one]
  have hblock (q : Modulus N) :
      (∑' p : (ZMod q.val)ˣ × ℤ, F (parameterRow ⟨q, p⟩)) = gaussianModulusBlock n ε q z := by
    have hq := hparam.sigma_factor q
    have hcomm : (∑' u : (ZMod q.val)ˣ, ∑' k : ℤ, F (parameterRow ⟨q, u, k⟩)) =
        ∑' k : ℤ, ∑' u : (ZMod q.val)ˣ, F (parameterRow ⟨q, u, k⟩) := hq.tsum_comm.symm
    calc
      _ = ∑' k : ℤ, ∑ u : (ZMod q.val)ˣ, F (parameterRow ⟨q, u, k⟩) := by
        rw [hq.tsum_prod, hcomm]
        simp only [tsum_fintype]
      _ = ∑' k : ℤ, (1 / (q.val : ℂ) ^ 2) *
          reciprocalBlock q.val n (gaussianLineKernel n q.val ε z.im) z.re k := by
        apply tsum_congr
        intro k
        simp only [F, gaussian_parameterRow, mul_assoc]
        rw [← Finset.mul_sum, sum_unit_reciprocal_eq_range]
      _ = _ := by rw [tsum_mul_left]; rfl
  have he : gaussianSeries N n ε z = ∑' r : PrimitiveRow N, F r :=
    ((primitiveRowEquiv N).symm.tsum_eq (fun q => gaussianTerm n ε q z)).symm
  rw [he, hsplit, hdiag, hparam.tsum_sigma]
  unfold groupedGaussianSeries
  congr 1
  exact tsum_congr hblock

end

end Erdos287.HolomorphicPoincare
