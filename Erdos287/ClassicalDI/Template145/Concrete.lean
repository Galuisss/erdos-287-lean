import Erdos287.ClassicalDI.Template145.Bounds
import Erdos287.ClassicalDI.Template145.Window
import Erdos287.ClassicalDI.Moments145.Gap
import Erdos287.ClassicalDI.Threshold.Obstruction

/-! The concrete template reduces the tail theorem to its genuine finite prime moments. -/

namespace Erdos287.ClassicalDI.Template145

attribute [local irreducible] sieveDimension M0

namespace GroupedTemplateConstruction

variable {L : ℕ} (G : GroupedTemplateConstruction L)

theorem finiteSieveWindow_subset_sieveInterval (M W : ℕ) :
    finiteSieveWindow (G.sieveParameter M) W ⊆ G.sieveInterval M :=
  Finset.filter_subset _ _

/-- The threshold absorbs the endpoint height in the good-edge geometry. -/
theorem point_div_scale_le (hL : 0 < L) {M : ℕ} (hM : M0 ≤ M)
    (hheight : G.template.height ≤ 2 ^ (3 * sieveDimension ^ 8 + 1))
    (i : Fin (145 * L)) :
    (G.template.point i : ℝ) / groupTemplateDistanceScale L ≤ (9 / 10000 : ℝ) * M := by
  have hS : (0 : ℝ) < groupTemplateDistanceScale L := by
    exact_mod_cast groupTemplateDistanceScale_pos hL
  have hSone : (1 : ℝ) ≤ groupTemplateDistanceScale L := by
    exact_mod_cast (groupTemplateDistanceScale_pos hL)
  have hpoint : 10000 * G.template.point i ≤ M :=
    (Nat.mul_le_mul_left 10000 (G.template.point_le_height i)).trans
      ((Threshold.ten_thousand_mul_height_lt_M0 hheight).le.trans hM)
  have hpointr : (10000 : ℝ) * G.template.point i ≤ M := by exact_mod_cast hpoint
  have hSM : (M : ℝ) ≤ (groupTemplateDistanceScale L : ℝ) * M :=
    le_mul_of_one_le_left (Nat.cast_nonneg M) hSone
  apply (div_le_iff₀ hS).mpr
  nlinarith

/-- Every affine value in the actual sieve interval exceeds its full obstruction numerator. -/
theorem obstruction_bound (hL : 0 < L) {n M : ℕ} (hM : M0 ≤ M)
    (hheight : G.template.height ≤ 2 ^ (3 * sieveDimension ^ 8 + 1))
    (hn : n ∈ G.sieveInterval M) (i : Fin (145 * L)) :
    B (M / G.template.primeForm i n) < G.template.primeForm i n := by
  let H := G.template.height
  let S : ℝ := groupTemplateDistanceScale L
  let scale : ℝ := (38997 / 1000 : ℝ) * S
  have hSone : (1 : ℝ) ≤ S := by
    dsimp [S]
    exact_mod_cast (Nat.succ_le_of_lt (groupTemplateDistanceScale_pos hL))
  have hscale : 1 ≤ scale := by dsimp [scale]; linarith
  have hMpos : 0 < M := Threshold.M0_pos.trans_le hM
  have hSM : 0 < S * M := mul_pos (by linarith) (by exact_mod_cast hMpos)
  have hpoint : (G.template.point i : ℝ) ≤ H * scale :=
    (show (G.template.point i : ℝ) ≤ H by exact_mod_cast G.template.point_le_height i).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg H) hscale)
  have hnscale : scale * M ≤ (G.template.modulus * n : ℝ) := by
    have h := (le_div_iff₀ hSM).mp (G.sieveInterval_scaled_bounds hL hMpos hn).1.le
    simpa only [scale, mul_assoc] using h
  have hbudget : H * B H ≤ M :=
    (Threshold.mul_B_lt_M0 (le_refl H) (G.height_ge_two hL) hheight).le.trans hM
  exact G.template.obstruction_quotient_lt_of_template_scale i n M H scale hbudget
    (by linarith) hpoint hnscale

end GroupedTemplateConstruction

/-- Once the concrete template height is bounded, the only remaining inputs are its actual
finite prime moments on a subset of the specified short interval. -/
theorem three_le_max_gap_of_concrete_prime_moments_of_height {r L : ℕ}
    (hr : 2 ≤ r) (s : Fin r → ℕ) (hs : StrictMono s)
    (hfirst : 1 < s ⟨0, by omega⟩) (hsum : ∑ i : Fin r, 1 / (s i : ℝ) = 1)
    (hL : 0 < L) (G : GroupedTemplateConstruction L)
    (hM : M0 ≤ s ⟨r - 1, by omega⟩)
    (hheight : G.template.height ≤ 2 ^ (3 * sieveDimension ^ 8 + 1))
    (t : Finset ℕ) (ht : t ⊆ G.sieveInterval (s ⟨r - 1, by omega⟩))
    (w : ℕ → ℝ) (hw : ∀ n ∈ t, 0 ≤ w n)
    (hpositive : 0 < groupFirstMoment t w (Moments145.primeGroupCount G.template (consecutiveGroups L)))
    (hratio : 145 * (∑ n ∈ t, w n) *
        groupSecondMoment t w (Moments145.primeGroupCount G.template (consecutiveGroups L)) /
      groupFirstMoment t w (Moments145.primeGroupCount G.template (consecutiveGroups L)) ^ 2 ≤
        Moments145.groupMomentRatioBound) :
    3 ≤ max_gap r s := by
  exact Moments145.three_le_max_gap_of_group_prime_moments hr s hs hfirst hsum G.template
    (consecutiveGroups L) (consecutiveGroups_monotone L) t w
    (groupTemplateDistanceScale L) (by exact_mod_cast groupTemplateDistanceScale_pos hL)
    (Threshold.M0_ge_100000.trans hM) (G.good_group_edge_bounds hL)
    (fun n hn => ⟨(G.sieveInterval_scaled_bounds hL (Threshold.M0_pos.trans_le hM) (ht hn)).1.le,
      (G.sieveInterval_scaled_bounds hL (Threshold.M0_pos.trans_le hM) (ht hn)).2⟩)
    (G.point_div_scale_le hL hM hheight)
    (fun n hn i _ => G.obstruction_bound hL hM hheight (ht hn) i) hw hpositive hratio

/-- For the actual sieve dimension and tail threshold, positive genuine prime moments with
the stated second-moment ratio give the required denominator gap. -/
theorem three_le_max_gap_of_concrete_prime_moments {r L : ℕ}
    (hr : 2 ≤ r) (s : Fin r → ℕ) (hs : StrictMono s)
    (hfirst : 1 < s ⟨0, by omega⟩) (hsum : ∑ i : Fin r, 1 / (s i : ℝ) = 1)
    (G : GroupedTemplateConstruction L) (hdim : 145 * L = sieveDimension)
    (hM : M0 ≤ s ⟨r - 1, by omega⟩)
    (t : Finset ℕ) (ht : t ⊆ G.sieveInterval (s ⟨r - 1, by omega⟩))
    (w : ℕ → ℝ) (hw : ∀ n ∈ t, 0 ≤ w n)
    (hpositive : 0 < groupFirstMoment t w (Moments145.primeGroupCount G.template (consecutiveGroups L)))
    (hratio : 145 * (∑ n ∈ t, w n) *
        groupSecondMoment t w (Moments145.primeGroupCount G.template (consecutiveGroups L)) /
      groupFirstMoment t w (Moments145.primeGroupCount G.template (consecutiveGroups L)) ^ 2 ≤
        Moments145.groupMomentRatioBound) :
    3 ≤ max_gap r s := by
  have hL : 0 < L := by have := sieveDimension_pos; omega
  exact three_le_max_gap_of_concrete_prime_moments_of_height hr s hs hfirst hsum hL G hM
    (by simpa only [hdim] using G.height_le_dyadic (by rw [hdim]; exact sieveDimension_ge_million))
    t ht w hw hpositive hratio

end Erdos287.ClassicalDI.Template145
