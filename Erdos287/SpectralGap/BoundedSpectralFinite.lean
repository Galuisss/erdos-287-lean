module

public import Erdos287.SpectralGap.CuspCompactOperator
public import Erdos287.KuznetsovRadial.SpectralPackets

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare KuznetsovRadial

noncomputable section

set_option backward.isDefEq.respectTransparency false

def surfaceBandFormLift {N : ℕ} (hN : 0 < N) (T : ℝ) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] SurfaceFormDomain hN :=
  (surfaceEnergyEmbedding hN).j.adjoint.comp
    (surfaceBorelCalculus hN (spectralBandMoment T) +
      surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc)

/-- Every original bounded spectral packet has its genuine lift into the original completed
Friedrichs form domain. -/
lemma surfaceBandFormLift_value {N : ℕ} (hN : 0 < N) (T : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    (surfaceEnergyEmbedding hN).j (surfaceBandFormLift hN T u) =
      surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u := by
  have hg := surface_packet_graph hN (spectralBand T) (spectralBandMoment T)
    (spectralBandMoment_eq T) u
  rw [surfaceBorelCalculus_band] at hg
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  have he := ((LinearPMap.image_iff hd).mpr hg).symm
  have hc := (surfaceEnergyEmbedding hN).operator_coordinates ⟨_, hd⟩
  change surfaceResolvent hN (surfaceLaplacian hN ⟨_, hd⟩ +
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) = _ at hc
  rw [he] at hc
  exact hc

/-- The intersection of the genuine bounded spectral subspace and the actual common all-cusp
kernel, both inside the original quotient-area Hilbert space. -/
def allCuspBoundedSpectralSpace {N : ℕ} (hN : 0 < N) (T : ℝ) :
    Submodule ℂ (Lp ℂ 2 (quotientArea N)) :=
  allCuspSurfaceSpace hN ⊓
    (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc -
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (quotientArea N))).ker

lemma allCuspBoundedSpectralSpace_isClosed {N : ℕ} (hN : 0 < N) (T : ℝ) :
    IsClosed (allCuspBoundedSpectralSpace hN T : Set (Lp ℂ 2 (quotientArea N))) :=
  (allCuspSurfaceSpace_isClosed hN).inter (ContinuousLinearMap.isClosed_ker _)

/-- Every bounded part of the original surface spectrum intersects the actual all-cusp kernel
in a finite-dimensional space. No discreteness or reducing-space input is used. -/
theorem finiteDimensional_allCuspBoundedSpectralSpace {N : ℕ} (hN : 0 < N) (T : ℝ) :
    FiniteDimensional ℂ (allCuspBoundedSpectralSpace hN T) := by
  let S := allCuspBoundedSpectralSpace hN T
  have hfix (u : S) : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u.val = u.val := by
    have hu := u.property.2
    change surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u.val - u.val = 0 at hu
    exact sub_eq_zero.mp hu
  let L : S →L[ℂ] allCuspFormSpace hN :=
    ((surfaceBandFormLift hN T).domRestrict S).codRestrict (allCuspFormSpace hN) (fun u => by
      change (surfaceEnergyEmbedding hN).j (surfaceBandFormLift hN T u.val) ∈ allCuspSurfaceSpace hN
      rw [surfaceBandFormLift_value, hfix]
      exact u.property.1)
  have hcompact : IsCompactOperator (fun u : S => u.val) := by
    have ht := (allCuspFormInclusion_isCompactOperator hN).comp_clm L
    convert ht using 1
    funext u
    exact (surfaceBandFormLift_value hN T u.val).trans (hfix u) |>.symm
  have hi := hcompact.codRestrict (fun u : S => u.property)
    (allCuspBoundedSpectralSpace_isClosed hN T)
  apply FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ)
  exact hi

end

end Erdos287.SpectralGap
