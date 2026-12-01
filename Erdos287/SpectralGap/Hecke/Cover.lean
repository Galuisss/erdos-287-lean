module

public import Erdos287.SpectralGap.CuspCharts
public import Erdos287.MaassPoincare.SurfaceL2

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma gamma0_level_mono {N M : ℕ} (hNM : N ∣ M) :
    CongruenceSubgroup.Gamma0 M ≤ CongruenceSubgroup.Gamma0 N := by
  intro γ hγ
  have hd : (M : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hγ)
  apply CongruenceSubgroup.Gamma0_mem.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  exact (show (N : ℤ) ∣ (M : ℤ) by exact_mod_cast hNM).trans hd

/-- The actual degeneracy dilation sends level `Np` congruence orbits to level `N` orbits. -/
theorem dilation_congruence_intertwiner {N p : ℕ} (hp : 0 < p)
    (γ : CongruenceSubgroup.Gamma0 (N * p)) :
    ∃ δ : CongruenceSubgroup.Gamma0 N, ∀ z : UpperHalfPlane,
      widthDilation hp • (γ.val • z) = δ.val • (widthDilation hp • z) := by
  have hdiv : ((N * p : ℕ) : ℤ) ∣ γ.val 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp γ.property)
  obtain ⟨k, hk⟩ := hdiv
  have hdet := Matrix.SpecialLinearGroup.det_coe γ.val
  rw [Matrix.det_fin_two] at hdet
  let δ : SL(2, ℤ) := ⟨!![γ.val 0 0, (p : ℤ) * γ.val 0 1; (N : ℤ) * k, γ.val 1 1], by
    rw [Matrix.det_fin_two_of]
    rw [hk] at hdet
    push_cast at hdet
    convert hdet using 1 <;> ring⟩
  have hδ : δ ∈ CongruenceSubgroup.Gamma0 N := by
    apply CongruenceSubgroup.Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact ⟨k, rfl⟩
  have hs : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg p)
  have hc : (γ.val 1 0 : ℝ) = (N : ℝ) * (p : ℝ) * k := by
    exact_mod_cast hk
  have he : widthDilation hp * (γ.val : SL(2, ℝ)) = (δ : SL(2, ℝ)) * widthDilation hp := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change (!![Real.sqrt (p : ℝ), 0; 0, (Real.sqrt (p : ℝ))⁻¹] *
      (γ.val : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) i j =
      ((!![γ.val 0 0, (p : ℤ) * γ.val 0 1; (N : ℤ) * k, γ.val 1 1] :
        Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) *
          !![Real.sqrt (p : ℝ), 0; 0, (Real.sqrt (p : ℝ))⁻¹]) i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
    all_goals try rw [hc]
    all_goals field_simp [hs] <;> simp only [hs2] <;> ring
  refine ⟨⟨δ, hδ⟩, fun z => ?_⟩
  have hz := congrArg (fun A : SL(2, ℝ) => A • z) he
  change (widthDilation hp * CuspNormalizer.realEmbedding γ.val) • z =
    (CuspNormalizer.realEmbedding δ * widthDilation hp) • z at hz
  simpa only [mul_smul, CuspNormalizer.realEmbedding_smul] using hz

/-- The identity degeneracy map between the actual congruence orbit surfaces. -/
def levelCover {N M : ℕ} (hNM : N ∣ M) : CongruenceSurface M → CongruenceSurface N :=
  Quotient.map' (fun z : UpperHalfPlane => z) (fun x y hxy => by
    obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp hxy
    obtain ⟨γ, rfl⟩ := gammaEffectiveProjection_surjective M h
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨gammaEffectiveProjection N ⟨γ.val, gamma0_level_mono hNM γ.property⟩, ?_⟩
    simpa only [gammaEffectiveProjection_smul] using hh)

@[simp] lemma levelCover_projection {N M : ℕ} (hNM : N ∣ M) (z : UpperHalfPlane) :
    levelCover hNM (surfaceProjection M z) = surfaceProjection N z := rfl

lemma levelCover_measurable {N M : ℕ} (hNM : N ∣ M) : Measurable (levelCover hNM) :=
  measurable_from_quotient.mpr measurable_quotient_mk''

/-- The dilation degeneracy map on the actual level-`Np` and level-`N` quotient surfaces. -/
def dilationCover {N p : ℕ} (hp : 0 < p) : CongruenceSurface (N * p) → CongruenceSurface N :=
  Quotient.map' (fun z => widthDilation hp • z) (fun x y hxy => by
    obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp hxy
    obtain ⟨γ, rfl⟩ := gammaEffectiveProjection_surjective (N * p) h
    obtain ⟨δ, hδ⟩ := dilation_congruence_intertwiner hp γ
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨gammaEffectiveProjection N δ, ?_⟩
    rw [gammaEffectiveProjection_smul, ← hδ]
    simpa only [gammaEffectiveProjection_smul] using congrArg (fun z => widthDilation hp • z) hh)

@[simp] lemma dilationCover_projection {N p : ℕ} (hp : 0 < p) (z : UpperHalfPlane) :
    dilationCover (N := N) hp (surfaceProjection (N * p) z) =
      surfaceProjection N (widthDilation hp • z) := rfl

lemma dilationCover_measurable {N p : ℕ} (hp : 0 < p) : Measurable (dilationCover (N := N) hp) :=
  measurable_from_quotient.mpr (measurable_quotient_mk''.comp (measurable_const_smul (widthDilation hp)))

end

end Erdos287.SpectralGap.Hecke
