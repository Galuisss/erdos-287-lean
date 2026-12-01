import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondZero.SignedMean
import Erdos287.DIPoisson.Block

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

set_option backward.isDefEq.respectTransparency false in
theorem secondZero_cell_eq (r : ℕ) (D C : ℝ) (u v c : ℕ+) (w : ℤ) :
    DIPoisson.cellFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C u v c w 0 = DIZeroFrequency.zeroTerm r D C u v c w := by
  simp only [DIPoisson.cellFrequency, DIPoisson.cellModulus,
    DICutoff.schwartzPhi_apply, Int.cast_zero, mul_zero, DIZeroFrequency.zeroTerm,
    Complex.real_smul]
  split_ifs <;> (try simp only [Int.cast_ofNat, Int.cast_zero, Nat.cast_zero]) <;> ring

theorem secondZero_term_norm_le (r : ℕ) {D : ℝ} (hD : 0 ≤ D) (C : ℝ)
    (u v c : ℕ+) (w : ℤ) :
    ‖DIZeroFrequency.zeroTerm r D C u v c w‖ ≤
      5 * D * (w.natAbs.gcd (v : ℕ) : ℝ) / (v : ℕ) *
        ((w.natAbs.gcd (c : ℕ) : ℝ) / (c : ℕ)) := by
  have hvc : (0 : ℝ) < ((v * c : ℕ+) : ℕ) := by exact_mod_cast (v * c).pos
  have hphi := DICutoff.phi_bounds r ((c : ℕ) / C)
  have hK (hu : (u : ℕ).Coprime ((v * c : ℕ+) : ℕ)) :
      ‖Kloosterman.sum ((v * c : ℕ+) : ℕ) 0
        ((w : ZMod ((v * c : ℕ+) : ℕ)) * (u : ZMod ((v * c : ℕ+) : ℕ))⁻¹)‖ ≤
          (w.natAbs.gcd (v : ℕ) : ℝ) * (w.natAbs.gcd (c : ℕ) : ℝ) := by
    have hh := DIZeroFrequency.ramanujan_raw_inverse_bound ((v * c : ℕ+) : ℕ) w u hu
    have hg := DIZeroFrequency.gcd_mul_le w.natAbs (v : ℕ) (c : ℕ) v.pos c.pos
    rw [Nat.gcd_comm] at hh
    exact hh.trans (by exact_mod_cast hg)
  unfold DIZeroFrequency.zeroTerm
  split_ifs with hu
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hphi.1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hD hvc.le)]
    calc
      _ ≤ 1 * (D / ((v * c : ℕ+) : ℕ)) *
          (5 * ((w.natAbs.gcd (v : ℕ) : ℝ) * (w.natAbs.gcd (c : ℕ) : ℝ))) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right hphi.2 (div_nonneg hD hvc.le))
          (mul_le_mul (DICutoff.schwartzPhi_fourier_bound r 0) (hK hu)
            (norm_nonneg _) (by norm_num)) (by positivity) (by positivity)
      _ = _ := by
        simp only [PNat.mul_coe, Nat.cast_mul]
        field_simp
  · simp only [norm_zero]
    positivity

theorem secondZero_inner_restricted (r : ℕ) {D C : ℝ} (hD : 0 ≤ D) (hC : 0 < C)
    (Cs : Finset ℕ+)
    (hCs : ∀ c ∈ Cs, C / 2 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 5 * C)
    (u v : ℕ+) (w : ℤ) (hw : w ≠ 0) :
    ‖∑ c ∈ Cs, DIZeroFrequency.zeroTerm r D C u v c w‖ ≤
      50 * D * (w.natAbs.gcd (v : ℕ) : ℝ) * w.natAbs.divisors.card / (v : ℕ) := by
  have hnat : ∀ c ∈ Cs.image (fun c : ℕ+ => (c : ℕ)),
      0 < c ∧ C / 2 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 5 * C := by
    intro c hc
    obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
    exact ⟨c'.pos, hCs c' hc'⟩
  have hsum : (∑ c ∈ Cs, (w.natAbs.gcd (c : ℕ) : ℝ) / (c : ℕ)) ≤
      10 * w.natAbs.divisors.card := by
    convert DIZeroFrequency.sum_gcd_div_le (Cs.image (fun c : ℕ+ => (c : ℕ)))
      hC hnat w.natAbs (Int.natAbs_pos.mpr hw) using 1
    rw [sum_image]
    exact fun _ _ _ _ hh => Subtype.ext hh
  calc
    _ ≤ ∑ c ∈ Cs, ‖DIZeroFrequency.zeroTerm r D C u v c w‖ := norm_sum_le _ _
    _ ≤ ∑ c ∈ Cs, 5 * D * (w.natAbs.gcd (v : ℕ) : ℝ) / (v : ℕ) *
        ((w.natAbs.gcd (c : ℕ) : ℝ) / (c : ℕ)) :=
      sum_le_sum fun c _ => secondZero_term_norm_le r hD C u v c w
    _ = (5 * D * (w.natAbs.gcd (v : ℕ) : ℝ) / (v : ℕ)) *
        (∑ c ∈ Cs, (w.natAbs.gcd (c : ℕ) : ℝ) / (c : ℕ)) := (mul_sum _ _ _).symm
    _ ≤ (5 * D * (w.natAbs.gcd (v : ℕ) : ℝ) / (v : ℕ)) *
        (10 * w.natAbs.divisors.card) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

theorem secondZero_inner_norm_le (r : ℕ) {D C : ℝ} (hD : 0 ≤ D) (hC : 0 < C)
    (Cs : Finset ℕ+) (u v : ℕ+) (w : ℤ) (hw : w ≠ 0) :
    ‖∑ c ∈ Cs, DIZeroFrequency.zeroTerm r D C u v c w‖ ≤
      50 * D * (w.natAbs.gcd (v : ℕ) : ℝ) * w.natAbs.divisors.card / (v : ℕ) := by
  let T : Finset ℕ+ := Cs.filter (fun c : ℕ+ => C / 2 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 5 * C)
  have he : (∑ c ∈ Cs, DIZeroFrequency.zeroTerm r D C u v c w) =
      ∑ c ∈ T, DIZeroFrequency.zeroTerm r D C u v c w := by
    symm
    apply sum_subset (filter_subset _ _)
    intro c hc hct
    have hn : ¬(C / 2 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 5 * C) := by
      simpa only [T, mem_filter, hc, true_and] using hct
    have hp : DICutoff.phi r ((c : ℕ) / C) = 0 := by
      by_cases hl : C / 2 ≤ (c : ℝ)
      · exact DICutoff.phi_eq_zero_right ((le_div_iff₀ hC).mpr (by
          have hh : ¬(c : ℝ) ≤ 5 * C := fun hh => hn ⟨hl, hh⟩
          linarith))
      · exact DICutoff.phi_eq_zero_left ((div_le_iff₀ hC).mpr (by linarith))
    simp [DIZeroFrequency.zeroTerm, hp]
  rw [he]
  exact secondZero_inner_restricted r hD hC T (fun c hc => (mem_filter.mp hc).2) u v w hw

/-- The original singleton-unit Poisson zero mode, with signed frequencies and
    arbitrary finite modulus carrier. -/
theorem secondZero_block_norm_sq_le (r : ℕ) {D C V₀ W₀ : ℝ}
    (hD : 0 ≤ D) (hC : 0 < C) (hV₀ : 1 ≤ V₀) (hW₀ : 1 ≤ W₀)
    (u : ℕ+) (V : Finset ℕ+) (W : Finset ℤ) (Cs : Finset ℕ+)
    (hV : ∀ v ∈ V, V₀ ≤ (v : ℝ) ∧ (v : ℝ) ≤ 4 * V₀)
    (hzero : ∀ w ∈ W, w ≠ 0) (hW : ∀ w ∈ W, (w.natAbs : ℝ) ≤ W₀)
    (B : ℕ+ → ℤ → ℂ) :
    ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C {u} V W Cs (fun _ v w => B v w) 0‖ ^ 2 ≤
      80000 * D ^ 2 * W₀ * (1 + Real.log W₀) ^ 3 * (1 + Real.log (4 * V₀)) ^ 3 *
        (∑ v ∈ V, ∑ w ∈ W, ‖B v w‖ ^ 2) := by
  let J := V ×ˢ W
  let A : ℕ+ × ℤ → ℝ := fun p => ‖B p.1 p.2‖
  let T : ℕ+ × ℤ → ℝ := fun p =>
    (p.2.natAbs.gcd (p.1 : ℕ) : ℝ) * p.2.natAbs.divisors.card / (p.1 : ℕ)
  have hmass : (∑ p ∈ J, A p ^ 2) = ∑ v ∈ V, ∑ w ∈ W, ‖B v w‖ ^ 2 := by
    simp only [J, A, sum_product]
  have hmean : (∑ p ∈ J, T p ^ 2) ≤
      32 * W₀ * (1 + Real.log W₀) ^ 3 * (1 + Real.log (4 * V₀)) ^ 3 := by
    simpa only [J, T, sum_product] using secondZero_signed_gcd_mean V W hV₀ hW₀ hV hzero hW
  have he : DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C {u} V W Cs (fun _ v w => B v w) 0 =
        ∑ v ∈ V, ∑ w ∈ W, B v w * ∑ c ∈ Cs, DIZeroFrequency.zeroTerm r D C u v c w := by
    simp only [DIPoisson.blockFrequency, DIPoisson.blockCells, sum_product, sum_singleton,
      secondZero_cell_eq, mul_sum]
  have hnorm : ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C {u} V W Cs (fun _ v w => B v w) 0‖ ≤ 50 * D * ∑ p ∈ J, A p * T p := by
    rw [he]
    simp only [J, A, T, sum_product, mul_sum]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro v hv
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro w hw
    rw [← mul_sum, norm_mul]
    calc
      _ ≤ ‖B v w‖ *
          (50 * D * (w.natAbs.gcd (v : ℕ) : ℝ) * w.natAbs.divisors.card / (v : ℕ)) :=
        mul_le_mul_of_nonneg_left (secondZero_inner_norm_le r hD hC Cs u v w (hzero w hw))
          (norm_nonneg _)
      _ = _ := by ring
  have hnormsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow] at hnormsq
  have hsq := hnormsq.trans (mul_le_mul_of_nonneg_left
    (sum_mul_sq_le_sq_mul_sq J A T) (sq_nonneg (50 * D)))
  rw [hmass] at hsq
  calc
    _ ≤ (50 * D) ^ 2 * ((∑ v ∈ V, ∑ w ∈ W, ‖B v w‖ ^ 2) *
        (32 * W₀ * (1 + Real.log W₀) ^ 3 * (1 + Real.log (4 * V₀)) ^ 3)) :=
      hsq.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmean
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))
    _ = _ := by ring

end
end Erdos287.PairPrimeMoment
