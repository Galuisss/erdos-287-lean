import Erdos287.MaassPoincare.CuspTransport.Spectral
import Erdos287.SpectralProbe.RegularSieve
import Erdos287.SpectralProbe.EigenCoefficients
import Erdos287.SpectralProbe.SurfaceRegular
import Erdos287.SpectralProbe.SurfaceExceptional

/-! Actual Atkin–Lehner cusp coefficients and the genuine two-cusp fixed spectral sieve. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial
open scoped ComplexConjugate

variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)

/-- The actual exceptional Fourier coefficient in the normalized cusp coordinate of `w`. -/
def cuspExceptionalCoefficient (f : Lp ℂ 2 (quotientArea (u * v))) (r : ℝ) (n : ℤ) : ℂ :=
  exceptionalCoefficient (Nat.mul_pos hu hv) (CuspTransport.unitary w hu f) r n

/-- The actual regular Fourier coefficient of the genuinely transported surface eigenvector. -/
def cuspRegularCoefficient (f : (surfaceLaplacian (Nat.mul_pos hu hv)).domain) (t : ℝ)
    (heig : surfaceLaplacian (Nat.mul_pos hu hv) f = ((1 / 4 + t ^ 2 : ℝ) : ℂ) • f.val) (n : ℤ) : ℂ :=
  regularCoefficient (Nat.mul_pos hu hv) (CuspTransport.domainUnitary w hu hv f) t
    (CuspTransport.surfaceEigenvector_unitary w hu hv f _ heig) n

/-- The exceptional coefficient is the true `K_r` coefficient of the actual normalized cusp lift. -/
theorem surfaceEigenvector_fourier_cuspExceptionalCoefficient
    (f : (surfaceLaplacian (Nat.mul_pos hu hv)).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 7 / 64)
    (heig : surfaceLaplacian (Nat.mul_pos hu hv) f = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • f.val)
    {n : ℤ} (hn : n ≠ 0) :
    heightFourierCoefficient (surfaceL2Lift (CuspTransport.unitary w hu f.val)) n
      =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun y =>
        (Real.sqrt y : ℂ) * cuspExceptionalCoefficient w hu hv f.val r n *
          (SpectralKernel.K r (2 * Real.pi * ((n.natAbs : ℝ) * y)) : ℂ) :=
  surfaceEigenvector_fourier_exceptionalCoefficient (Nat.mul_pos hu hv)
    (CuspTransport.domainUnitary w hu hv f) hr hr'
    (CuspTransport.surfaceEigenvector_unitary w hu hv f _ heig) hn

/-- The regular coefficient is the true `K_{it}` coefficient of the normalized cusp eigenvector. -/
theorem surfaceEigenvector_fourier_cuspRegularCoefficient
    (f : (surfaceLaplacian (Nat.mul_pos hu hv)).domain) (t : ℝ)
    (heig : surfaceLaplacian (Nat.mul_pos hu hv) f = ((1 / 4 + t ^ 2 : ℝ) : ℂ) • f.val)
    {n : ℤ} (hn : n ≠ 0) :
    heightFourierCoefficient (surfaceL2Lift (CuspTransport.unitary w hu f.val)) n
      =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun y =>
        (Real.sqrt y : ℂ) * cuspRegularCoefficient w hu hv f t heig n *
          (BesselTransform.kCosine t (2 * Real.pi * ((n.natAbs : ℝ) * y)) : ℂ) :=
  surfaceEigenvector_fourier_regularCoefficient (Nat.mul_pos hu hv)
    (CuspTransport.domainUnitary w hu hv f) t
    (CuspTransport.surfaceEigenvector_unitary w hu hv f _ heig) hn

/-- The actual fixed exceptional sieve at every concrete Atkin–Lehner normalized cusp, with the
same explicit constant as the proved cusp-infinity bound. -/
theorem fixed_cusp_exceptional_large_sieve {ι : Type*}
    (f : ι → (surfaceLaplacian (Nat.mul_pos hu hv)).domain)
    (horth : Orthonormal ℂ (fun j => (f j).val))
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (J : Finset ι) (r : ι → ℝ) (hr : ∀ j ∈ J, 0 ≤ r j ∧ r j ≤ 7 / 64)
    (heig : ∀ j ∈ J, surfaceLaplacian (Nat.mul_pos hu hv) (f j) =
      ((1 / 4 - r j ^ 2 : ℝ) : ℂ) • (f j).val) :
    ∑ j ∈ J, (max (1 : ℝ) (((u * v : ℕ) : ℝ) / P)) ^ (2 * r j) *
      ‖∑ n ∈ I, a n * cuspExceptionalCoefficient w hu hv (f j).val (r j) n‖ ^ 2 ≤
      100000000 * (1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  exact fixed_exceptional_large_sieve (Nat.mul_pos hu hv) (fun j => CuspTransport.domainUnitary w hu hv (f j))
    (CuspTransport.orthonormal_domainUnitary w hu hv f horth) I a hP hn0 hnP J r hr
    (fun j hj => CuspTransport.surfaceEigenvector_unitary w hu hv (f j) _ (heig j hj))

/-- The actual regular `T`-sum sieve at every concrete normalized cusp, retaining the original
constant and spectral cutoff. -/
theorem fixed_cusp_regular_large_sieve {ι : Type*}
    (f : ι → (surfaceLaplacian (Nat.mul_pos hu hv)).domain)
    (horth : Orthonormal ℂ (fun j => (f j).val))
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (J : Finset ι) (t : ι → ℝ) {T : ℝ} (hT : 1 ≤ T)
    (ht : ∀ j ∈ J, 0 ≤ t j ∧ t j ≤ T)
    (heig : ∀ j, surfaceLaplacian (Nat.mul_pos hu hv) (f j) =
      ((1 / 4 + t j ^ 2 : ℝ) : ℂ) • (f j).val) :
    ∑ j ∈ J, ‖∑ n ∈ I, a n * cuspRegularCoefficient w hu hv (f j) (t j) (heig j) n‖ ^ 2 /
      Real.cosh (Real.pi * t j) ≤
      Real.exp 300000 * (1 + T) ^ 2 * (1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  exact fixed_regular_large_sieve (Nat.mul_pos hu hv) (fun j => CuspTransport.domainUnitary w hu hv (f j))
    (CuspTransport.orthonormal_domainUnitary w hu hv f horth) I a hP hn0 hnP J t hT ht
    (fun j => CuspTransport.surfaceEigenvector_unitary w hu hv (f j) _ (heig j))

/-- Joint cusp-infinity and normalized-cusp exceptional bound, with the same single constant. -/
theorem fixed_twoCusp_exceptional_large_sieve {ι : Type*}
    (f : ι → (surfaceLaplacian (Nat.mul_pos hu hv)).domain)
    (horth : Orthonormal ℂ (fun j => (f j).val))
    (I : Finset ℤ) (a b : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (J : Finset ι) (r : ι → ℝ) (hr : ∀ j ∈ J, 0 ≤ r j ∧ r j ≤ 7 / 64)
    (heig : ∀ j ∈ J, surfaceLaplacian (Nat.mul_pos hu hv) (f j) =
      ((1 / 4 - r j ^ 2 : ℝ) : ℂ) • (f j).val) :
    ∑ j ∈ J, (max (1 : ℝ) (((u * v : ℕ) : ℝ) / P)) ^ (2 * r j) *
      (‖∑ n ∈ I, a n * exceptionalCoefficient (Nat.mul_pos hu hv) (f j).val (r j) n‖ ^ 2 +
        ‖∑ n ∈ I, b n * cuspExceptionalCoefficient w hu hv (f j).val (r j) n‖ ^ 2) ≤
      100000000 * (1 + P / (u * v : ℕ)) * ((∑ n ∈ I, ‖a n‖ ^ 2) + ∑ n ∈ I, ‖b n‖ ^ 2) := by
  have hInf := fixed_exceptional_large_sieve (Nat.mul_pos hu hv) f horth I a hP hn0 hnP J r hr heig
  have hc := fixed_cusp_exceptional_large_sieve w hu hv f horth I b hP hn0 hnP J r hr heig
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  exact (add_le_add hInf hc).trans_eq (by ring)

/-- Joint cusp-infinity and normalized-cusp regular bound, retaining the same full `T`-sum budget. -/
theorem fixed_twoCusp_regular_large_sieve {ι : Type*}
    (f : ι → (surfaceLaplacian (Nat.mul_pos hu hv)).domain)
    (horth : Orthonormal ℂ (fun j => (f j).val))
    (I : Finset ℤ) (a b : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (J : Finset ι) (t : ι → ℝ) {T : ℝ} (hT : 1 ≤ T)
    (ht : ∀ j ∈ J, 0 ≤ t j ∧ t j ≤ T)
    (heig : ∀ j, surfaceLaplacian (Nat.mul_pos hu hv) (f j) =
      ((1 / 4 + t j ^ 2 : ℝ) : ℂ) • (f j).val) :
    ∑ j ∈ J,
      (‖∑ n ∈ I, a n * regularCoefficient (Nat.mul_pos hu hv) (f j) (t j) (heig j) n‖ ^ 2 +
        ‖∑ n ∈ I, b n * cuspRegularCoefficient w hu hv (f j) (t j) (heig j) n‖ ^ 2) /
        Real.cosh (Real.pi * t j) ≤
      Real.exp 300000 * (1 + T) ^ 2 * (1 + P / (u * v : ℕ)) *
        ((∑ n ∈ I, ‖a n‖ ^ 2) + ∑ n ∈ I, ‖b n‖ ^ 2) := by
  have hInf := fixed_regular_large_sieve (Nat.mul_pos hu hv) f horth I a hP hn0 hnP J t hT ht heig
  have hc := fixed_cusp_regular_large_sieve w hu hv f horth I b hP hn0 hnP J t hT ht heig
  simp_rw [add_div]
  rw [Finset.sum_add_distrib]
  exact (add_le_add hInf hc).trans_eq (by ring)


/-- The canonical genuine radial coefficient vector at the actual normalized cusp. Its Fourier
coefficient normalization is exactly the existing infinity band vector transported by `U⁻¹`. -/
def cuspBandCoefficientVector (T : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    Lp ℂ 2 (quotientArea (u * v)) :=
  (CuspTransport.unitary w hu).symm (bandCoefficientVector (Nat.mul_pos hu hv) T I a hn0)

lemma cuspBandCoefficientVector_sum (T : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    cuspBandCoefficientVector w hu hv T I a hn0 =
      ∑ n : I, a n • (CuspTransport.unitary w hu).symm
        (bandRadialCoefficient (Nat.mul_pos hu hv) T n (hn0 n n.property)) := by
  simp only [cuspBandCoefficientVector, bandCoefficientVector, map_sum, map_smul]

lemma cuspBandCoefficientVector_inner (T : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (f : Lp ℂ 2 (quotientArea (u * v))) :
    inner ℂ f (cuspBandCoefficientVector w hu hv T I a hn0) =
      inner ℂ (CuspTransport.unitary w hu f) (bandCoefficientVector (Nat.mul_pos hu hv) T I a hn0) :=
  (CuspTransport.unitary_inner_left w hu f _).symm

lemma cuspBandCoefficientVector_projection (T : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    surfaceSpectralProjection (Nat.mul_pos hu hv) (Icc 0 T) measurableSet_Icc
      (cuspBandCoefficientVector w hu hv T I a hn0) = cuspBandCoefficientVector w hu hv T I a hn0 := by
  have hh := CuspTransport.surfaceSpectralProjection_unitary w.inverse hu hv (Icc 0 T) measurableSet_Icc
    (bandCoefficientVector (Nat.mul_pos hu hv) T I a hn0)
  simpa only [CuspTransport.unitary_inverse_apply, bandCoefficientVector_projection, cuspBandCoefficientVector] using hh

lemma cuspBandCoefficientVector_norm (T : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    ‖cuspBandCoefficientVector w hu hv T I a hn0‖ = ‖bandCoefficientVector (Nat.mul_pos hu hv) T I a hn0‖ :=
  (CuspTransport.unitary w hu).symm.norm_map _

/-- The canonical cusp vector retains the complete actual surface scalar spectral measure. -/
lemma cuspBandCoefficientVector_spectralMeasure (T : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    surfaceSpectralMeasure (Nat.mul_pos hu hv) (cuspBandCoefficientVector w hu hv T I a hn0) =
      surfaceSpectralMeasure (Nat.mul_pos hu hv) (bandCoefficientVector (Nat.mul_pos hu hv) T I a hn0) := by
  simpa only [CuspTransport.unitary_inverse_apply, cuspBandCoefficientVector] using
    CuspTransport.surfaceSpectralMeasure_unitary w.inverse hu hv
      (bandCoefficientVector (Nat.mul_pos hu hv) T I a hn0)

/-- The complete actual regular surface spectral-mass bound at the normalized cusp, including its
continuous spectrum and retaining the original canonical band-vector normalization. -/
theorem fixed_cusp_regular_surface_large_sieve {T : ℝ} (hT : 1 ≤ T)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r in regularSpectralBand T, 1 / Real.cosh (Real.pi * Real.sqrt (r - 1 / 4))
      ∂surfaceSpectralMeasure (Nat.mul_pos hu hv)
        (cuspBandCoefficientVector w hu hv (1 / 4 + T ^ 2) I (fun n => conj (a n)) hn0)) ≤
      Real.exp 300000 * (1 + T) ^ 2 * (1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  rw [cuspBandCoefficientVector_spectralMeasure]
  exact fixed_regular_surface_large_sieve (Nat.mul_pos hu hv) hT I a hP hn0 hnP

/-- Joint true cusp-infinity and normalized-cusp regular spectral mass, with one unchanged
large-sieve constant and the sum of the two coefficient masses. -/
theorem fixed_twoCusp_regular_surface_large_sieve {T : ℝ} (hT : 1 ≤ T)
    (I : Finset ℤ) (a b : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r in regularSpectralBand T, 1 / Real.cosh (Real.pi * Real.sqrt (r - 1 / 4))
      ∂surfaceSpectralMeasure (Nat.mul_pos hu hv)
        (bandCoefficientVector (Nat.mul_pos hu hv) (1 / 4 + T ^ 2) I (fun n => conj (a n)) hn0)) +
    (∫ r in regularSpectralBand T, 1 / Real.cosh (Real.pi * Real.sqrt (r - 1 / 4))
      ∂surfaceSpectralMeasure (Nat.mul_pos hu hv)
        (cuspBandCoefficientVector w hu hv (1 / 4 + T ^ 2) I (fun n => conj (b n)) hn0)) ≤
      Real.exp 300000 * (1 + T) ^ 2 * (1 + P / (u * v : ℕ)) *
        ((∑ n ∈ I, ‖a n‖ ^ 2) + ∑ n ∈ I, ‖b n‖ ^ 2) := by
  exact (add_le_add
    (fixed_regular_surface_large_sieve (Nat.mul_pos hu hv) hT I a hP hn0 hnP)
    (fixed_cusp_regular_surface_large_sieve w hu hv hT I b hP hn0 hnP)).trans_eq (by ring)


/-- The complete exceptional surface spectral-mass bound at the genuine normalized cusp, with
its actual canonical band vector and the original `10⁸` constant. -/
theorem fixed_cusp_exceptional_surface_large_sieve
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r in exceptionalSpectralBand,
      (max (1 : ℝ) (((u * v : ℕ) : ℝ) / P)) ^ (2 * Real.sqrt (1 / 4 - r))
      ∂surfaceSpectralMeasure (Nat.mul_pos hu hv)
        (cuspBandCoefficientVector w hu hv (1 / 4) I (fun n => conj (a n)) hn0)) ≤
      100000000 * (1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  rw [cuspBandCoefficientVector_spectralMeasure]
  exact fixed_exceptional_surface_large_sieve (Nat.mul_pos hu hv) I a hP hn0 hnP

/-- Joint actual cusp-infinity and normalized-cusp exceptional spectral mass, preserving the same
canonical normalization, `7/64` band and single `10⁸` sieve constant. -/
theorem fixed_twoCusp_exceptional_surface_large_sieve
    (I : Finset ℤ) (a b : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r in exceptionalSpectralBand,
      (max (1 : ℝ) (((u * v : ℕ) : ℝ) / P)) ^ (2 * Real.sqrt (1 / 4 - r))
      ∂surfaceSpectralMeasure (Nat.mul_pos hu hv)
        (bandCoefficientVector (Nat.mul_pos hu hv) (1 / 4) I (fun n => conj (a n)) hn0)) +
    (∫ r in exceptionalSpectralBand,
      (max (1 : ℝ) (((u * v : ℕ) : ℝ) / P)) ^ (2 * Real.sqrt (1 / 4 - r))
      ∂surfaceSpectralMeasure (Nat.mul_pos hu hv)
        (cuspBandCoefficientVector w hu hv (1 / 4) I (fun n => conj (b n)) hn0)) ≤
      100000000 * (1 + P / (u * v : ℕ)) *
        ((∑ n ∈ I, ‖a n‖ ^ 2) + ∑ n ∈ I, ‖b n‖ ^ 2) := by
  exact (add_le_add
    (fixed_exceptional_surface_large_sieve (Nat.mul_pos hu hv) I a hP hn0 hnP)
    (fixed_cusp_exceptional_surface_large_sieve w hu hv I b hP hn0 hnP)).trans_eq (by ring)

end

end Erdos287.SpectralProbe
