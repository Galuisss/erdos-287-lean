module

public import Erdos287.MaassPoincare.CuspInfinitySpace
public import Erdos287.MaassPoincare.ZeroMode.SmallHeight
public import Erdos287.MaassPoincare.ZeroMode.TestEquation

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff

noncomputable section

/-- The zero-mode Euler equation for `A+I` has no nonzero genuine quotient `L²` coefficient. The
large-height tail removes the growing power, and small-height packing removes the negative power. -/
lemma mem_cuspInfinitySpace_of_shifted_test {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (htest : ZeroMode.ShiftedTestEquation hN u) :
    u ∈ cuspInfinitySpace hN := by
  obtain ⟨c, hc, hae, hode, htail⟩ := ZeroMode.exists_regular_of_shifted_test hN u htest
  let s : ℝ := Real.sqrt (5 / 4)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s ^ 2 = 5 / 4 := Real.sq_sqrt (by norm_num)
  have hs : 1 / 2 < s := by nlinarith
  have hEuler : ∀ y, 0 < y → iteratedDeriv 2 c y =
      ((((s ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * c y) := by
    intro y hy
    rw [hode y hy, hs2]
    norm_num
  obtain ⟨ρ, hρ⟩ := ZeroMode.exists_decaying_power_of_contDiff hspos hc hEuler (htail 1 (by norm_num))
  have hmodel : ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (surfaceL2Lift u) 0 y =
      ρ * ZeroMode.power (1 / 2 - s) y := by
    filter_upwards [hae] with y hy hypos
    exact (hy hypos).trans (hρ y hypos)
  have hρ0 := ZeroMode.surface_zeroMode_coefficient_eq_zero_of_negative_power hN u
    (by linarith : 1 / 2 - s < 0) ρ hmodel
  apply mem_cuspInfinitySpace_of_zeroMode hN u
  simpa only [hρ0, zero_mul] using hmodel

/-- The actual bounded resolvent of the surface Laplacian preserves the closed constant-term-zero
subspace at cusp infinity. -/
lemma surfaceResolvent_mem_cuspInfinitySpace {N : ℕ} (hN : 0 < N)
    (f : Lp ℂ 2 (quotientArea N)) (hf : f ∈ cuspInfinitySpace hN) :
    surfaceResolvent hN f ∈ cuspInfinitySpace hN := by
  apply mem_cuspInfinitySpace_of_shifted_test hN (surfaceResolvent hN f)
  intro φ hφ b B hb hcut
  let u : (surfaceLaplacian hN).domain := ⟨surfaceResolvent hN f, ⟨f, rfl⟩⟩
  have hAu : surfaceLaplacian hN u = f - surfaceResolvent hN f :=
    (surfaceEnergyEmbedding hN).operator_resolvent f
  have hg := poincare_mem_surfaceLaplacian_graph hN 0 hφ hb hcut
  have hp : poincareL2 hN 0 hφ.continuous hb hcut ∈ (surfaceLaplacian hN).domain :=
    LinearPMap.mem_domain_of_mem_graph hg
  let p : (surfaceLaplacian hN).domain := ⟨poincareL2 hN 0 hφ.continuous hb hcut, hp⟩
  have hAp : surfaceLaplacian hN p = laplacianSeedL2 hN 0 hφ hb hcut :=
    ((LinearPMap.image_iff hp).mpr hg).symm
  have hh := (surfaceEnergyEmbedding hN).operator_isFormalAdjoint u p
  change inner ℂ (surfaceLaplacian hN u) p.val = inner ℂ u.val (surfaceLaplacian hN p) at hh
  rw [hAu, hAp, inner_sub_left] at hh
  have hfP := (mem_cuspInfinitySpace_iff_inner hN f).mp hf φ hφ b B hb hcut
  change inner ℂ f p.val = 0 at hfP
  rw [hfP, zero_sub] at hh
  exact hh.symm

lemma surfaceResolvent_mem_cuspInfinitySpace_orthogonal {N : ℕ} (hN : 0 < N)
    (f : Lp ℂ 2 (quotientArea N)) (hf : f ∈ (cuspInfinitySpace hN)ᗮ) :
    surfaceResolvent hN f ∈ (cuspInfinitySpace hN)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro v hv
  change inner ℂ v ((surfaceEnergyEmbedding hN).resolvent f) = 0
  rw [← (surfaceEnergyEmbedding hN).resolvent_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact Submodule.inner_right_of_mem_orthogonal (surfaceResolvent_mem_cuspInfinitySpace hN v hv) hf

instance cuspInfinitySpace_completeSpace {N : ℕ} (hN : 0 < N) :
    CompleteSpace (cuspInfinitySpace hN) := (cuspInfinitySpace_isClosed hN).completeSpace_coe

/-- The actual orthogonal projection onto the closed zero-constant-term surface subspace. -/
def cuspInfinityProjection {N : ℕ} (hN : 0 < N) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  (cuspInfinitySpace hN).starProjection

/-- The closed cusp-infinity subspace genuinely reduces the actual surface resolvent. -/
lemma cuspInfinityProjection_surfaceResolvent {N : ℕ} (hN : 0 < N)
    (f : Lp ℂ 2 (quotientArea N)) :
    cuspInfinityProjection hN (surfaceResolvent hN f) =
      surfaceResolvent hN (cuspInfinityProjection hN f) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
    (surfaceResolvent_mem_cuspInfinitySpace hN _ ((cuspInfinitySpace hN).starProjection_apply_mem f))
  simpa only [map_sub] using surfaceResolvent_mem_cuspInfinitySpace_orthogonal hN _
    ((cuspInfinitySpace hN).sub_starProjection_mem_orthogonal f)

lemma cuspInfinityProjection_mem_surfaceLaplacian_domain {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) :
    cuspInfinityProjection hN u.val ∈ (surfaceLaplacian hN).domain := by
  change ∃ f, surfaceResolvent hN f = cuspInfinityProjection hN u.val
  obtain ⟨f, hf⟩ := u.property
  refine ⟨cuspInfinityProjection hN f, ?_⟩
  rw [← cuspInfinityProjection_surfaceResolvent hN f]
  exact congrArg (cuspInfinityProjection hN) hf

/-- The orthogonal cusp-infinity projection preserves the genuine unbounded operator domain and
commutes with the actual surface Laplacian there. -/
lemma surfaceLaplacian_cuspInfinityProjection {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) :
    surfaceLaplacian hN ⟨cuspInfinityProjection hN u.val,
      cuspInfinityProjection_mem_surfaceLaplacian_domain hN u⟩ =
        cuspInfinityProjection hN (surfaceLaplacian hN u) := by
  rcases u with ⟨u, f, rfl⟩
  have hPu : (⟨cuspInfinityProjection hN (surfaceResolvent hN f),
      cuspInfinityProjection_mem_surfaceLaplacian_domain hN
        ⟨surfaceResolvent hN f, ⟨f, rfl⟩⟩⟩ : (surfaceLaplacian hN).domain) =
      ⟨surfaceResolvent hN (cuspInfinityProjection hN f), ⟨cuspInfinityProjection hN f, rfl⟩⟩ :=
    Subtype.ext (cuspInfinityProjection_surfaceResolvent hN f)
  calc
    _ = surfaceLaplacian hN
        ⟨surfaceResolvent hN (cuspInfinityProjection hN f), ⟨cuspInfinityProjection hN f, rfl⟩⟩ :=
      congrArg (fun v : (surfaceLaplacian hN).domain => surfaceLaplacian hN v) hPu
    _ = cuspInfinityProjection hN f - surfaceResolvent hN (cuspInfinityProjection hN f) :=
      (surfaceEnergyEmbedding hN).operator_resolvent _
    _ = cuspInfinityProjection hN (f - surfaceResolvent hN f) := by
      rw [map_sub, cuspInfinityProjection_surfaceResolvent hN f]
    _ = _ := congrArg (cuspInfinityProjection hN) ((surfaceEnergyEmbedding hN).operator_resolvent f).symm

end

end Erdos287.MaassPoincare
