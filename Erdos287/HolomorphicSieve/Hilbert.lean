module

public import Erdos287.HolomorphicSieve.Weighted
public import Erdos287.HolomorphicSieve.Area
public import Erdos287.PoincareBound.Hilbert
public import Erdos287.PoincareBound.InvariantMass

/-! Native cusp forms in the genuine Petersson Hilbert space. -/

@[expose] public section

namespace Erdos287.HolomorphicSieve

noncomputable section

open MeasureTheory Set MaassPoincare UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

lemma weighted_memLp {N k : ℕ} [NeZero N] (f : Forms N k) :
    MemLp (weighted k f) 2 (volume.restrict (congruenceDomain N)) := by
  have hf := weighted_continuous k (ModularFormClass.continuous f)
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  let : IsFiniteMeasure (volume.restrict (congruenceDomain N)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using volume_congruenceDomain_lt_top N⟩
  obtain ⟨C, hC⟩ := CuspFormClass.petersson_bounded_left (k : ℤ)
    (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) f f
  apply Integrable.of_bound (hf.norm.pow 2).aestronglyMeasurable C
  filter_upwards [] with z
  have hh := hC z
  rw [← weighted_inner, inner_self_eq_norm_sq_to_K] at hh
  simp only [norm_pow, RCLike.norm_ofReal, abs_norm] at hh
  change ‖‖weighted k f z‖ ^ 2‖ ≤ C
  rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖weighted k f z‖)]

def peterssonVector {N k : ℕ} [NeZero N] (f : Forms N k) :
    Lp ℂ 2 (volume.restrict (congruenceDomain N)) :=
  (weighted_memLp f).toLp (weighted k f)

lemma peterssonVector_ae {N k : ℕ} [NeZero N] (f : Forms N k) :
    peterssonVector f =ᵐ[volume.restrict (congruenceDomain N)] weighted k f :=
  (weighted_memLp f).coeFn_toLp

lemma peterssonVector_norm_sq {N k : ℕ} [NeZero N] (f : Forms N k) :
    ‖peterssonVector f‖ ^ 2 = ∫ z in congruenceDomain N, ‖weighted k f z‖ ^ 2 := by
  rw [PoincareBound.l2_norm_sq_eq_integral]
  exact integral_congr_ae ((peterssonVector_ae f).mono (fun z hz => by dsimp only; rw [hz]))

lemma peterssonVector_add {N k : ℕ} [NeZero N] (f g : Forms N k) :
    peterssonVector (f + g) = peterssonVector f + peterssonVector g := by
  apply Lp.ext
  filter_upwards [peterssonVector_ae (f + g), peterssonVector_ae f,
    peterssonVector_ae g, Lp.coeFn_add (peterssonVector f) (peterssonVector g)] with z hfg hf hg ha
  rw [hfg, ha]
  simp only [Pi.add_apply, hf, hg]
  change weighted k ((f : UpperHalfPlane → ℂ) + g) z = _
  exact congrFun (weighted_add k f g) z

lemma peterssonVector_smul {N k : ℕ} [NeZero N] (c : ℂ) (f : Forms N k) :
    peterssonVector (c • f) = c • peterssonVector f := by
  apply Lp.ext
  filter_upwards [peterssonVector_ae (c • f), peterssonVector_ae f,
    Lp.coeFn_smul c (peterssonVector f)] with z hcf hf hc
  rw [hcf, hc]
  simp only [Pi.smul_apply, hf]
  change weighted k (c • (f : UpperHalfPlane → ℂ)) z = _
  exact congrFun (weighted_smul k c f) z

def peterssonLinear {N k : ℕ} [NeZero N] :
    Forms N k →ₗ[ℂ] Lp ℂ 2 (volume.restrict (congruenceDomain N)) where
  toFun := peterssonVector
  map_add' := peterssonVector_add
  map_smul' := peterssonVector_smul

lemma weighted_highStrip_integrable_and_bound {N k : ℕ} [NeZero N] (hN : 0 < N) (f : Forms N k)
    {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun z => ‖weighted k f z‖ ^ 2) (highStrip b) ∧
      (∫ z in highStrip b, ‖weighted k f z‖ ^ 2) ≤
        (1 + Real.pi / ((N : ℝ) * b)) * ‖peterssonVector (N := N) f‖ ^ 2 := by
  have hm := weighted_continuous k (ModularFormClass.continuous f)
  have hfd := (memLp_two_iff_integrable_sq_norm (weighted_memLp f).aestronglyMeasurable).mp
    (weighted_memLp f)
  have hh := PoincareBound.invariant_lintegral_highStrip_le hN
    (fun z => ENNReal.ofReal (‖weighted k f z‖ ^ 2))
    (hm.norm.pow 2).measurable.ennreal_ofReal
    (fun g z => congrArg ENNReal.ofReal (weighted_norm_sq_invariant f g z)) hb
  rw [← ofReal_integral_eq_lintegral_ofReal hfd
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)), ← peterssonVector_norm_sq] at hh
  have hi : IntegrableOn (fun z => ‖weighted k f z‖ ^ 2) (highStrip b) := by
    refine ⟨(hm.norm.pow 2).aestronglyMeasurable, ?_⟩
    have hfin := hh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top
      ENNReal.ofReal_ne_top.lt_top)
    change (∫⁻ z in highStrip b, ‖‖weighted k f z‖ ^ 2‖ₑ) < ⊤
    simpa only [Real.enorm_eq_ofReal (sq_nonneg _)] using hfin
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))] at hh
  have hC : 0 ≤ 1 + Real.pi / ((N : ℝ) * b) := by positivity
  rw [← ENNReal.ofReal_mul hC] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (sq_nonneg _))).mp hh

end

end Erdos287.HolomorphicSieve
