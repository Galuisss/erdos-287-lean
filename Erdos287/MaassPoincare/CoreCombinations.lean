module

public import Erdos287.MaassPoincare.PoincareCore
public import Erdos287.PoincareBound.Hilbert

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory
open scoped ContDiff

lemma poincareL2_mem_poincareCoreDomain {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    poincareL2 hN n hφ.continuous hb hcut ∈ (poincareCoreOperator hN).domain := by
  change poincareL2 hN n hφ.continuous hb hcut ∈
    (poincareCoreGraph hN).map (LinearMap.fst ℂ _ _)
  apply Submodule.mem_map.mpr
  exact ⟨(poincareL2 hN n hφ.continuous hb hcut, laplacianSeedL2 hN n hφ hb hcut),
    Submodule.subset_span ⟨n, φ, hφ, b, B, hb, hcut, rfl⟩, rfl⟩

/-- Every actual finite synthesis of smooth compact-height Poincaré vectors belongs to the genuine
positive Hermitian differential core. -/
lemma combinationL2_mem_poincareCoreDomain {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, ContDiff ℝ ∞ (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    PoincareBound.combinationL2 hN I a φ (fun n hn => (hφ n hn).continuous) hb hcut ∈
      (poincareCoreOperator hN).domain := by
  classical
  let v : ℤ → Lp ℂ 2 (quotientArea N) := fun n =>
    if hn : n ∈ I then poincareL2 hN n (hφ n hn).continuous hb (hcut n hn) else 0
  have hv (n : ℤ) (hn : n ∈ I) : v n = poincareL2 hN n (hφ n hn).continuous hb (hcut n hn) :=
    by simp only [v, hn, ↓reduceDIte]
  have hm : (∑ n ∈ I, a n • v n) ∈ (poincareCoreOperator hN).domain := by
    apply Submodule.sum_mem
    intro n hn
    apply Submodule.smul_mem
    rw [hv n hn]
    exact poincareL2_mem_poincareCoreDomain hN n (hφ n hn) hb (hcut n hn)
  have hvec : PoincareBound.combinationL2 hN I a φ (fun n hn => (hφ n hn).continuous) hb hcut =
      ∑ n ∈ I, a n • v n := by
    apply Lp.ext
    have hsum := Lp.coeFn_finsetSum I (fun n => a n • v n)
    have hterms (n : ℤ) (hn : n ∈ I) : ⇑(a n • v n) =ᵐ[quotientArea N]
        (fun u => a n * seriesOnSurface N n (φ n) u) := by
      have hp := (memLp_seriesOnSurface hN n (hφ n hn).continuous hb (hcut n hn)).coeFn_toLp
      have hs := Lp.coeFn_smul (a n) (v n)
      rw [hv n hn] at hs
      rw [hv n hn]
      filter_upwards [hp, hs] with u hu hvu
      change (poincareL2 hN n (hφ n hn).continuous hb (hcut n hn)) u = seriesOnSurface N n (φ n) u at hu
      simpa only [Pi.smul_apply, smul_eq_mul, hu] using hvu
    have hseries := hsum.trans (eventuallyEq_sum hterms)
    have hc := (PoincareBound.memLp_surfaceCombination hN I a φ
      (fun n hn => (hφ n hn).continuous) hb hcut).coeFn_toLp
    apply hc.trans
    filter_upwards [hseries] with u hu
    change (∑ n ∈ I, a n * seriesOnSurface N n (φ n) u) = _
    change (∑ n ∈ I, a n • v n) u = (∑ n ∈ I, fun u => a n * seriesOnSurface N n (φ n) u) u at hu
    rw [Finset.sum_apply] at hu
    exact hu.symm
  rwa [← hvec] at hm

end Erdos287.MaassPoincare
