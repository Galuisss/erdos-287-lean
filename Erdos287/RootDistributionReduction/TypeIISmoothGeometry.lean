import Erdos287.RootDistributionReduction.TypeIIGeometry
import Erdos287.RootDistributionReduction.FixedScale
import Erdos287.DICutoff

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset

attribute [local irreducible] sieveDimension M26

theorem sixteen_slope_tiny_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) :
    16 * (A.primeSlopes i : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hAiD : (A.primeSlopes i : ℝ) ≤ A.modulus := by
    exact_mod_cast Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus i)
  have hW : (1 : ℝ) ≤ preSieveModulus (preSieveCutoff sieveDimension) A.modulus := by exact_mod_cast preSieveModulus_pos _ _
  have hk : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  apply le_trans _ (fixed_scale_tiny_M26 A hD hN)
  calc
    _ ≤ 16 * (A.modulus : ℝ) := mul_le_mul_of_nonneg_left hAiD (by norm_num)
    _ = 16 * (A.modulus : ℝ) * 1 * 1 := by ring
    _ ≤ _ := by gcongr; norm_num

/-- Enlarging the scaled long box by four covers the whole support of the
actual cutoff while keeping the polynomial values inside the M26 cube budget. -/
theorem hb_typeII_smooth_product_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {L T t block c a u v : ℕ}
    (hTN : (T : ℝ) ≤ 10 * N) (ht : t ≤ A.primeForm (e (.inl 0)) T)
    (huc : u ∈ Ico (2 ^ c) (2 ^ (c + 1))) (hva : v ∈ Ico (2 ^ a) (2 ^ (a + 1)))
    (hproduct : u * v ∈ dyadicSlice (Ioc (A.primeForm (e (.inl 0)) L) t) block) :
    (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ (c + 2)) * (2 : ℝ) ^ (a + 1) ≤ N ^ (2 : ℕ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hloU : (2 : ℝ) ^ c ≤ u := by exact_mod_cast (mem_Ico.mp huc).1
  have hloV : (2 : ℝ) ^ a ≤ v := by exact_mod_cast (mem_Ico.mp hva).1
  have hint := mem_Ioc.mp (mem_filter.mp hproduct).1
  have hp : (u : ℝ) * v ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
    (show (u : ℝ) * v ≤ A.primeForm (e (.inl 0)) T by exact_mod_cast hint.2.trans ht).trans
      (primeForm_endpoint_bounds_M26 A hD hN (e (.inl 0)) hTN)
  have hfixed := sixteen_slope_tiny_M26 A hD hN (e (.inl 1))
  have hscale : (2 : ℝ) ^ (c + 2) = 4 * (2 : ℝ) ^ c := by rw [pow_add]; norm_num; ring
  calc
    _ = 16 * (A.primeSlopes (e (.inl 1)) : ℝ) * ((2 : ℝ) ^ c * (2 : ℝ) ^ a) := by rw [hscale, pow_succ]; ring
    _ ≤ (16 * (A.primeSlopes (e (.inl 1)) : ℝ)) * ((u : ℝ) * v) := by gcongr
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 + 1 / (10 : ℝ) ^ 18) := mul_le_mul hfixed hp (by positivity) (by positivity)
    _ = N ^ (1 + 2 / (10 : ℝ) ^ 18) := by rw [← Real.rpow_add hN0]; congr 1; ring
    _ ≤ N ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    _ = _ := Real.rpow_natCast N 2

theorem smooth_cutoff_long_bound {M : ℝ} (hM : 0 < M) {u : ℕ}
    (hphi : DICutoff.phi DICutoff.order ((u : ℝ) / M) ≠ 0) : 0 < u ∧ (u : ℝ) ≤ 8 * M := by
  have hs := DICutoff.support_phi_subset DICutoff.order hphi
  have hlo : M / 2 ≤ (u : ℝ) := by
    have hh := (le_div_iff₀ hM).mp hs.1
    linarith only [hh]
  have hhi : (u : ℝ) ≤ 5 * M := (div_le_iff₀ hM).mp hs.2
  exact ⟨by exact_mod_cast (show (0 : ℝ) < u by linarith only [hlo, hM]), by linarith only [hhi, hM]⟩

end

end Erdos287.PairPrimeMoment
