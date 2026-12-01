import Erdos287.ClassicalDI.TypeI.Geometry.FirstCompletion
import Erdos287.ClassicalDI.TypeI.Gram.NativeBox

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

theorem firstAuxModulusCap_one_le {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (auxBlock : ℕ) :
    1 ≤ firstAuxModulusCap A e auxBlock := by
  have hi : (1 : ℝ) ≤ A.primeSlopes (e (.inl 0)) := by exact_mod_cast A.primeSlopes_pos _
  have hw : (1 : ℝ) ≤ modulus A := by exact_mod_cast modulus_pos A
  unfold firstAuxModulusCap
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_mul_of_one_le_of_one_le hi hw))
    (one_le_pow₀ (by norm_num))

theorem actualNativeBox_of_scales {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x m ρ M : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (auxBlock mainBlock : ℕ)
    (h : Payment.TypeIRegion (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock) ρ m)
    (hm : m ≤ dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock + 1 / 100)
    (g : FixedScales x (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock) ρ m)
    (d R₀ H₀ : ℕ) (hd : 0 < d) (hR₀ : 0 < R₀) (hH₀ : 0 < H₀)
    (hdcap : (d : ℝ) ≤ x ^ typeISmoothingExponent)
    (hRpow : (d : ℝ) * R₀ = x ^ ρ) (hM : x ^ m ≤ M)
    (hHcap : (H₀ : ℝ) ≤ firstPairCutoff A e N M auxBlock mainBlock)
    (ε : ℤ) (hε : ε ≠ 0) (R H Cb Ns : Finset ℕ)
    (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hCb : ∀ c ∈ Cb, g.C ≤ c ∧ (c : ℝ) ≤ 2 * g.C)
    (hNs : ∀ v ∈ Ns, g.D ≤ v ∧ (v : ℝ) ≤ 2 * g.D)
    (hgU : g.U = firstAuxUnitScale A e auxBlock)
    (hgR : g.R = (d : ℝ) * R₀)
    (hgW : g.Wcap = 4 * ((Gram.actualGramFrequency A e ε).natAbs : ℝ) * R₀ * H₀) :
    Gram.NativeBox A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
      auxBlock g d R₀ H₀ ε R H Cb Ns := by
  have hx := hN.trans hNx
  have hx1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hR0 : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have hH0 : (0 : ℝ) < H₀ := by exact_mod_cast hH₀
  have hfreq := actualGramFrequency_nonzero A e hε
  have hA1 : (1 : ℝ) ≤ (Gram.actualGramFrequency A e ε).natAbs := by
    exact_mod_cast (Int.natAbs_pos.mpr hfreq)
  have hR1 : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have hH1 : (1 : ℝ) ≤ H₀ := by exact_mod_cast hH₀
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hW1 : 1 ≤ g.Wcap := by
    rw [hgW]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hA1) hR1) hH1
  have hRp1 : 1 ≤ g.R := by rw [hgR]; exact one_le_mul_of_one_le_of_one_le hd1 hR1
  let gs := g.shell hx (4 * g.R ^ 2) g.Wcap (by nlinarith only [sq_nonneg g.R]) le_rfl hW1
    (by linarith only [hW1])
  obtain ⟨hV1, hC1, hD1, hUx, hVx, hCx, hDx, hUVx, hClo, hT⟩ := gs.length_bounds hx h hm
  have hscale : 4 * ((d : ℝ) * R₀) ^ 2 ≤ x := by simpa only [gs, FixedScales.shell, hgR] using hVx
  have hx3 : x ≤ x ^ (3 : ℕ) := by
    simpa only [Real.rpow_one, Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (1 : ℝ) ≤ (3 : ℕ))
  have hcap := firstCompletion_length hx1 h
    (show 0 ≤ firstAuxModulusCap A e auxBlock from (zero_le_one.trans (firstAuxModulusCap_one_le A e auxBlock)))
    (firstAuxModulusCap_power_M0 A e hD hN hNx auxBlock) hd0 hdcap hRpow hH0.le
    (hHcap.trans (firstPairCutoff_power_M0 A e hD hN hNx hM auxBlock mainBlock))
  have hHlong : (H₀ : ℝ) ≤ R₀ :=
    (le_mul_of_one_le_left hH0.le (firstAuxModulusCap_one_le A e auxBlock)).trans hcap
  have hFH (a : ActualAux A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock) :
      firstFixedModulus A e a.val * H₀ ≤ R₀ := by
    exact_mod_cast (mul_le_mul_of_nonneg_right (firstAuxModulusCap_bounds A e N _ auxBlock a) hH0.le).trans hcap
  refine {
    free_one := hD1
    short_one := hC1
    cap_one := hW1
    divisor_pos := hd
    height_pos := hH₀
    fixed_long := ?_
    fixed_height := hFH
    frequency_ne := hfreq
    long_support := hR
    height_support := hH
    short_support := hCb
    free_support := hNs
    long_eq := hgR
    cap_eq := hgW
    unit_support := ?_
    scale_bound := ?_
    row_support := ?_
    height_support_pos := ?_
    product_bound := ?_ }
  · intro a
    exact (le_mul_of_one_le_right (Nat.zero_le _) hH₀).trans (hFH a)
  · intro a
    rw [hgU]
    exact actualGramUnit_in_auxWindow A e N _ auxBlock a
  · convert hscale.trans hx3 using 1 <;> push_cast <;> ring
  · intro r hr
    have hb := mem_Ico.mp (hR hr)
    have hr0 := hR₀.trans_le hb.1
    have hrhi : (r : ℝ) ≤ 2 * R₀ := by exact_mod_cast hb.2.le
    refine ⟨hr0, ?_⟩
    push_cast
    apply (mul_le_mul_of_nonneg_left hrhi hd0.le).trans
    apply le_trans _ (hscale.trans hx3)
    nlinarith only [sq_nonneg ((d : ℝ) * R₀ - 1), one_le_mul_of_one_le_of_one_le hd1 hR1]
  · intro t ht
    exact hH₀.trans_le (mem_Ico.mp (hH ht)).1
  · intro r hr t ht
    have hrhi : (r : ℝ) ≤ 2 * R₀ := by exact_mod_cast (mem_Ico.mp (hR hr)).2.le
    have hthi : (t : ℝ) ≤ 2 * H₀ := by exact_mod_cast (mem_Ico.mp (hH ht)).2.le
    have hh := mul_le_mul hrhi hthi (Nat.cast_nonneg _) (by positivity)
    push_cast
    apply hh.trans
    apply le_trans _ (hscale.trans hx3)
    have hRle : (R₀ : ℝ) ≤ (d : ℝ) * R₀ := le_mul_of_one_le_left hR0.le hd1
    nlinarith only [pow_le_pow_left₀ hR0.le hRle 2,
      mul_le_mul_of_nonneg_left hHlong (show (0 : ℝ) ≤ 4 * R₀ by positivity)]

end
end Erdos287.ClassicalDI.TypeI
