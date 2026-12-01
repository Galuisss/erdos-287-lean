module

public import Erdos287.MaassPoincare.CuspTransport.Resolvent
public import Erdos287.KuznetsovRadial.SpectralPackets

@[expose] public section

namespace Erdos287.MaassPoincare.CuspTransport

open MeasureTheory Set CuspNormalizer SpectralResolution

noncomputable section

variable {u v : ℕ} (w : Data u v) (hu : 0 < u) (hv : 0 < v)

/-- Every genuine bounded Borel spectral packet is transported by the actual Atkin–Lehner unitary. -/
lemma surfaceBorelCalculus_unitary (b : BoundedBorelFunction ℝ)
    (f : Lp ℂ 2 (quotientArea (u * v))) :
    surfaceBorelCalculus (Nat.mul_pos hu hv) b (unitary w hu f) =
      unitary w hu (surfaceBorelCalculus (Nat.mul_pos hu hv) b f) :=
  KuznetsovRadial.surfaceBorelCalculus_commuting (Nat.mul_pos hu hv) (unitaryOperator w hu)
    (surfaceResolvent_commute_unitaryOperator w hu hv) b f

/-- The full actual surface projection-valued measure commutes with the real normalizer action. -/
lemma surfaceSpectralProjection_unitary (B : Set ℝ) (hB : MeasurableSet B)
    (f : Lp ℂ 2 (quotientArea (u * v))) :
    surfaceSpectralProjection (Nat.mul_pos hu hv) B hB (unitary w hu f) =
      unitary w hu (surfaceSpectralProjection (Nat.mul_pos hu hv) B hB f) :=
  KuznetsovRadial.surfaceSpectralProjection_commuting (Nat.mul_pos hu hv) (unitaryOperator w hu)
    (surfaceResolvent_commute_unitaryOperator w hu hv) B hB f

/-- Actual unbounded-domain transport of a genuine surface vector. -/
def domainUnitary (f : (surfaceLaplacian (Nat.mul_pos hu hv)).domain) :
    (surfaceLaplacian (Nat.mul_pos hu hv)).domain :=
  ⟨unitary w hu f.val, unitary_mem_surfaceLaplacian_domain w hu hv f⟩

lemma surfaceEigenvector_unitary (f : (surfaceLaplacian (Nat.mul_pos hu hv)).domain) (r : ℂ)
    (heig : surfaceLaplacian (Nat.mul_pos hu hv) f = r • f.val) :
    surfaceLaplacian (Nat.mul_pos hu hv) (domainUnitary w hu hv f) = r • (domainUnitary w hu hv f).val := by
  calc
    _ = unitary w hu (surfaceLaplacian (Nat.mul_pos hu hv) f) := surfaceLaplacian_unitary w hu hv f
    _ = unitary w hu (r • f.val) := congrArg (unitary w hu) heig
    _ = _ := (unitary w hu).map_smul r f.val

lemma orthonormal_unitary {ι : Type*} (f : ι → Lp ℂ 2 (quotientArea (u * v)))
    (horth : Orthonormal ℂ f) : Orthonormal ℂ (fun i => unitary w hu (f i)) :=
  horth.comp_linearIsometryEquiv (unitary w hu)

lemma orthonormal_domainUnitary {ι : Type*} (f : ι → (surfaceLaplacian (Nat.mul_pos hu hv)).domain)
    (horth : Orthonormal ℂ (fun i => (f i).val)) :
    Orthonormal ℂ (fun i => (domainUnitary w hu hv (f i)).val) :=
  orthonormal_unitary w hu _ horth

lemma surfaceSpectralMeasure_unitary (f : Lp ℂ 2 (quotientArea (u * v))) :
    surfaceSpectralMeasure (Nat.mul_pos hu hv) (unitary w hu f) =
      surfaceSpectralMeasure (Nat.mul_pos hu hv) f := by
  apply Measure.ext
  intro B hB
  have hpair := surfaceSpectralProjection_inner (Nat.mul_pos hu hv) B hB (unitary w hu f)
  rw [surfaceSpectralProjection_unitary w hu hv, unitary_inner,
    surfaceSpectralProjection_inner] at hpair
  have he := Complex.ofReal_injective hpair
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he.symm

end

end Erdos287.MaassPoincare.CuspTransport
