module

public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Geometry.Manifold.SmoothApprox

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set Function
open scoped ContDiff ENNReal NNReal

/-- Smooth approximation inside an actual open complex coordinate domain. The approximants are
ambient smooth functions with compact support contained in that domain, while the measure lives on
the genuine open subtype. -/
lemma exists_smooth_compact_inside_open {U : Set ℂ} (hU : IsOpen U)
    (ν : Measure U) [ν.Regular]
    {f : U → ℂ} (hf : MemLp f 2 ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → ℂ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ tsupport g ⊆ U ∧
      MemLp (fun x : U => g x.val) 2 ν ∧
      eLpNorm (f - fun x : U => g x.val) 2 ν ≤ ENNReal.ofReal ε := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨g, hgc, hge, hgcont, hgm⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (ENNReal.ofReal_pos.mpr hε2).ne'
  by_cases hgzero : g =ᵐ[ν] 0
  · refine ⟨0, HasCompactSupport.zero, contDiff_const, by simp, MemLp.zero, ?_⟩
    calc
      eLpNorm (f - fun x : U => (0 : ℂ → ℂ) x.val) 2 ν = eLpNorm (f - g) 2 ν := by
        apply eLpNorm_congr_ae
        filter_upwards [hgzero] with x hx
        simp [hx]
      _ ≤ ENNReal.ofReal (ε / 2) := hge
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)
  have hK : ν (tsupport g) ≠ ⊤ := hgc.measure_lt_top.ne
  have hKpos : 0 < (ν (tsupport g)).toReal := by
    rw [← Measure.measure_support_eq_zero_iff _] at hgzero
    exact ENNReal.toReal_pos (pos_mono (subset_tsupport g) (pos_of_ne_zero hgzero)).ne' hK
  let δ : ℝ := ε / 2 * (ν (tsupport g)).toReal ^ (-(1 / 2 : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδbound : ENNReal.ofReal δ * ν (tsupport g) ^ (1 / (2 : ℝ≥0∞).toReal) ≤
      ENNReal.ofReal (ε / 2) := by
    norm_num only [ENNReal.toReal_ofNat]
    rw [← ENNReal.ofReal_toReal hK, ENNReal.ofReal_rpow_of_pos hKpos,
      ← ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_le_ofReal_iff hε2.le]
    dsimp [δ]
    rw [mul_assoc, ← Real.rpow_add hKpos, neg_add_cancel, Real.rpow_zero, mul_one]
  let g₀ : ℂ → ℂ := Subtype.val.extend g 0
  have hg₀cont : Continuous g₀ := HasCompactSupport.continuous_extend_zero hU hgcont hgc
  have hg₀c : HasCompactSupport g₀ := hgc.extend_zero continuous_subtype_val
  have hg₀supp : tsupport g₀ ⊆ U :=
    (hgc.tsupport_extend_zero_subset continuous_subtype_val).trans (Subtype.coe_image_subset _ _)
  have hg₀val (x : U) : g₀ x.val = g x := Subtype.val_injective.extend_apply g 0 x
  obtain ⟨G, hGdiff, hGdist, hGsupport⟩ := hg₀cont.exists_contDiff_approx ⊤
    (ε := fun _ => δ) continuous_const (fun _ => hδ)
  have hGsupp : tsupport G ⊆ U := (closure_mono hGsupport).trans hg₀supp
  have hGc : HasCompactSupport G := hg₀c.mono hGsupport
  have hsupport : support (fun x : U => G x.val) ⊆ support g := by
    intro x hx
    have hh := hGsupport hx
    change g₀ x.val ≠ 0 at hh
    change g x ≠ 0
    rwa [hg₀val] at hh
  have hrestrc : HasCompactSupport (fun x : U => G x.val) := hgc.mono hsupport
  have hrestrcont : Continuous (fun x : U => G x.val) := hGdiff.continuous.comp continuous_subtype_val
  have hrestrm : MemLp (fun x : U => G x.val) 2 ν := hrestrcont.memLp_of_hasCompactSupport hrestrc
  have herror : eLpNorm (g - fun x : U => G x.val) 2 ν ≤ ENNReal.ofReal (ε / 2) := by
    refine (eLpNorm_sub_le_of_dist_bdd ν (by norm_num) hgc.measurableSet.nullMeasurableSet hδ.le
      (hgcont.sub hrestrcont).aestronglyMeasurable ?_ (subset_tsupport g)
      (hsupport.trans (subset_tsupport g))).trans hδbound
    intro x
    rw [dist_comm]
    simpa only [hg₀val] using (hGdist x.val).le
  refine ⟨G, hGc, hGdiff, hGsupp, hrestrm, ?_⟩
  have he : f - (fun x : U => G x.val) = (f - g) - ((fun x : U => G x.val) - g) := by abel
  rw [he]
  calc
    eLpNorm ((f - g) - ((fun x : U => G x.val) - g)) 2 ν ≤
        eLpNorm (f - g) 2 ν + eLpNorm ((fun x : U => G x.val) - g) 2 ν :=
      eLpNorm_sub_le (by norm_num)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
      rw [eLpNorm_sub_comm (f := fun x : U => G x.val) (g := g)]
      exact add_le_add hge herror
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]

end Erdos287.MaassPoincare
