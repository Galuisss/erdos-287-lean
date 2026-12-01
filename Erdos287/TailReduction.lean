import Erdos287.TemplateConstruction
import Erdos287.TemplateParameterBounds
import Erdos287.PrimeScale

/-! The concrete template reduces the tail theorem to its genuine finite prime moments. -/

namespace Erdos287

attribute [local irreducible] sieveDimension M26

namespace GroupedTemplateConstruction

variable {L : ℕ} (G : GroupedTemplateConstruction L)

/-- Sieve-variable scale `N=SM/D`. -/
noncomputable def sieveParameter (M : ℕ) : ℝ :=
  (groupTemplateDistanceScale L : ℝ) * M / G.template.modulus

/-- The actual short interval used by the 26-group sieve. -/
noncomputable def sieveInterval (M : ℕ) : Finset ℕ :=
  Finset.Icc ⌈(6997 / 1000 : ℝ) * G.sieveParameter M⌉₊
    ⌊(6999 / 1000 : ℝ) * G.sieveParameter M⌋₊

theorem sieveInterval_scaled_bounds (hL : 0 < L) {n M : ℕ} (hM : 0 < M)
    (hn : n ∈ G.sieveInterval M) :
    (6997 / 1000 : ℝ) ≤
        (G.template.modulus * n : ℝ) / ((groupTemplateDistanceScale L : ℝ) * M) ∧
    (G.template.modulus * n : ℝ) / ((groupTemplateDistanceScale L : ℝ) * M) ≤
        (6999 / 1000 : ℝ) := by
  have hS : (0 : ℝ) < groupTemplateDistanceScale L := by
    exact_mod_cast groupTemplateDistanceScale_pos hL
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hD : (0 : ℝ) < G.template.modulus := by exact_mod_cast G.template.modulus_pos
  have hSM : (0 : ℝ) < (groupTemplateDistanceScale L : ℝ) * M := mul_pos hS hMr
  obtain ⟨hnl, hnu⟩ := Finset.mem_Icc.mp hn
  have hlo : (6997 / 1000 : ℝ) * G.sieveParameter M ≤ n := Nat.ceil_le.mp hnl
  have hhi : (n : ℝ) ≤ (6999 / 1000 : ℝ) * G.sieveParameter M :=
    (Nat.le_floor_iff (by dsimp [sieveParameter]; positivity)).mp hnu
  dsimp only [sieveParameter] at hlo hhi
  have hnl' : (6997 / 1000 : ℝ) * ((groupTemplateDistanceScale L : ℝ) * M) ≤
      (G.template.modulus : ℝ) * n := by
    have h := (mul_le_mul_of_nonneg_left hlo hD.le)
    field_simp at h
    nlinarith
  have hnu' : (G.template.modulus : ℝ) * n ≤
      (6999 / 1000 : ℝ) * ((groupTemplateDistanceScale L : ℝ) * M) := by
    have h := (mul_le_mul_of_nonneg_left hhi hD.le)
    field_simp at h
    nlinarith
  exact ⟨(le_div_iff₀ hSM).mpr hnl', (div_le_iff₀ hSM).mpr hnu'⟩

theorem height_ge_two (hL : 0 < L) : 2 ≤ G.template.height := by
  let i : Fin (26 * L) := ⟨0, by omega⟩
  let j : Fin (26 * L) := ⟨1, by omega⟩
  have hi := G.template.positive i
  have hij := G.template.increasing (show i < j by change (0 : ℕ) < 1; omega)
  have hj := G.template.point_le_height j
  omega

/-- The threshold absorbs the endpoint height in the good-edge geometry. -/
theorem point_div_scale_le (hL : 0 < L) {M : ℕ} (hM : M26 ≤ M)
    (hheight : G.template.height ≤ 2 ^ (3 * sieveDimension ^ 8 + 1))
    (i : Fin (26 * L)) :
    (G.template.point i : ℝ) / groupTemplateDistanceScale L ≤ (9 / 10000 : ℝ) * M := by
  have hS : (0 : ℝ) < groupTemplateDistanceScale L := by
    exact_mod_cast groupTemplateDistanceScale_pos hL
  have hSone : (1 : ℝ) ≤ groupTemplateDistanceScale L := by
    exact_mod_cast (groupTemplateDistanceScale_pos hL)
  have hpoint : 10000 * G.template.point i ≤ M :=
    (Nat.mul_le_mul_left 10000 (G.template.point_le_height i)).trans
      ((ten_thousand_mul_height_le_M26 hheight).trans hM)
  have hpointr : (10000 : ℝ) * G.template.point i ≤ M := by exact_mod_cast hpoint
  have hSM : (M : ℝ) ≤ (groupTemplateDistanceScale L : ℝ) * M :=
    le_mul_of_one_le_left (Nat.cast_nonneg M) hSone
  apply (div_le_iff₀ hS).mpr
  nlinarith

/-- Every affine value in the actual sieve interval exceeds its full obstruction numerator. -/
theorem obstruction_bound (hL : 0 < L) {n M : ℕ} (hM : M26 ≤ M)
    (hheight : G.template.height ≤ 2 ^ (3 * sieveDimension ^ 8 + 1))
    (hn : n ∈ G.sieveInterval M) (i : Fin (26 * L)) :
    B (M / G.template.primeForm i n) < G.template.primeForm i n := by
  let H := G.template.height
  let S : ℝ := groupTemplateDistanceScale L
  let scale : ℝ := (6997 / 1000 : ℝ) * S
  have hSone : (1 : ℝ) ≤ S := by
    dsimp [S]
    exact_mod_cast (Nat.succ_le_of_lt (groupTemplateDistanceScale_pos hL))
  have hscale : 1 ≤ scale := by dsimp [scale]; linarith
  have hMpos : 0 < M := M26_pos.trans_le hM
  have hSM : 0 < S * M := mul_pos (by linarith) (by exact_mod_cast hMpos)
  have hpoint : (G.template.point i : ℝ) ≤ H * scale :=
    (show (G.template.point i : ℝ) ≤ H by exact_mod_cast G.template.point_le_height i).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg H) hscale)
  have hnscale : scale * M ≤ (G.template.modulus * n : ℝ) := by
    have h := (le_div_iff₀ hSM).mp (G.sieveInterval_scaled_bounds hL hMpos hn).1
    simpa only [scale, mul_assoc] using h
  have hbudget : H * B H ≤ M :=
    (mul_B_le_M26_of_template_height (le_refl H) (G.height_ge_two hL) hheight).trans hM
  exact G.template.obstruction_quotient_lt_of_template_scale i n M H scale hbudget
    (by linarith) hpoint hnscale

end GroupedTemplateConstruction

/-- Once the concrete template height is bounded, the only remaining inputs are its actual
finite prime moments on a subset of the specified short interval. -/
theorem three_le_max_gap_of_concrete_prime_moments_of_height {r L : ℕ}
    (hr : 2 ≤ r) (s : Fin r → ℕ) (hs : StrictMono s)
    (hfirst : 1 < s ⟨0, by omega⟩) (hsum : ∑ i : Fin r, 1 / (s i : ℝ) = 1)
    (hL : 0 < L) (G : GroupedTemplateConstruction L)
    (hM : M26 ≤ s ⟨r - 1, by omega⟩)
    (hheight : G.template.height ≤ 2 ^ (3 * sieveDimension ^ 8 + 1))
    (t : Finset ℕ) (ht : t ⊆ G.sieveInterval (s ⟨r - 1, by omega⟩))
    (w : ℕ → ℝ) (hw : ∀ n ∈ t, 0 ≤ w n)
    (hpositive : 0 < groupFirstMoment t w (G.template.primeGroupCount (consecutiveGroups L)))
    (hratio : 26 * (∑ n ∈ t, w n) *
        groupSecondMoment t w (G.template.primeGroupCount (consecutiveGroups L)) /
      groupFirstMoment t w (G.template.primeGroupCount (consecutiveGroups L)) ^ 2 ≤
        groupMomentRatioBound) :
    3 ≤ max_gap r s := by
  exact three_le_max_gap_of_group_prime_moments hr s hs hfirst hsum G.template
    (consecutiveGroups L) (consecutiveGroups_monotone L) t w
    (groupTemplateDistanceScale L) (by exact_mod_cast groupTemplateDistanceScale_pos hL)
    (M26_ge_100000.trans hM) (G.good_group_edge_bounds hL)
    (fun n hn => G.sieveInterval_scaled_bounds hL (M26_pos.trans_le hM) (ht hn))
    (G.point_div_scale_le hL hM hheight)
    (fun n hn i _ => G.obstruction_bound hL hM hheight (ht hn) i) hw hpositive hratio

/-- For the actual sieve dimension and tail threshold, positive genuine prime moments with
the stated second-moment ratio give the required denominator gap. -/
theorem three_le_max_gap_of_concrete_prime_moments {r L : ℕ}
    (hr : 2 ≤ r) (s : Fin r → ℕ) (hs : StrictMono s)
    (hfirst : 1 < s ⟨0, by omega⟩) (hsum : ∑ i : Fin r, 1 / (s i : ℝ) = 1)
    (G : GroupedTemplateConstruction L) (hdim : 26 * L = sieveDimension)
    (hM : M26 ≤ s ⟨r - 1, by omega⟩)
    (t : Finset ℕ) (ht : t ⊆ G.sieveInterval (s ⟨r - 1, by omega⟩))
    (w : ℕ → ℝ) (hw : ∀ n ∈ t, 0 ≤ w n)
    (hpositive : 0 < groupFirstMoment t w (G.template.primeGroupCount (consecutiveGroups L)))
    (hratio : 26 * (∑ n ∈ t, w n) *
        groupSecondMoment t w (G.template.primeGroupCount (consecutiveGroups L)) /
      groupFirstMoment t w (G.template.primeGroupCount (consecutiveGroups L)) ^ 2 ≤
        groupMomentRatioBound) :
    3 ≤ max_gap r s := by
  have hL : 0 < L := by have := sieveDimension_pos; omega
  exact three_le_max_gap_of_concrete_prime_moments_of_height hr s hs hfirst hsum hL G hM
    (G.height_le_at_sieveDimension hdim) t ht w hw hpositive hratio

end Erdos287
