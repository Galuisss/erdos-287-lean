import Erdos287.ClassicalDI.Moments145.PrimeCounts
import Erdos287.ClassicalDI.Moments145.Ratio
import Erdos287.ClassicalDI.Template145.Geometry

/-! Finite prime counts connect the sieve moments to template edges. -/

namespace Erdos287.ClassicalDI.Moments145

variable {k : ℕ} (A : IntegerTemplate k)

/-- The aggregate moment bound selects two actual prime forms on a good edge. -/
theorem exists_prime_good_edge_of_moments (group : Fin k → Fin 145)
    (hgroup : Monotone group) (t : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ n ∈ t, 0 ≤ w n)
    (hfirst : 0 < groupFirstMoment t w (primeGroupCount A group))
    (hratio : 145 * (∑ n ∈ t, w n) * groupSecondMoment t w (primeGroupCount A group) /
      groupFirstMoment t w (primeGroupCount A group) ^ 2 ≤ groupMomentRatioBound) :
    ∃ n ∈ t, ∃ i j : Fin k, i < j ∧
      (A.primeForm i n).Prime ∧ (A.primeForm j n).Prime ∧
      39 ≤ (group j).val - (group i).val ∧ (group j).val - (group i).val ≤ 106 := by
  obtain ⟨n, hn, g, h, hg, hh, hlo, hhi⟩ :=
    exists_good_group_pair_of_ratio t w (primeGroupCount A group) hw
      (fun n _ g => primeGroupCount_nonneg A group n g) hfirst hratio
  obtain ⟨i, hgi, hi⟩ := (primeGroupCount_pos_iff A group n g).mp hg
  obtain ⟨j, hgj, hj⟩ := (primeGroupCount_pos_iff A group n h).mp hh
  have hgh : g < h := by change g.val < h.val; omega
  have hij : i < j := lt_of_not_ge fun hji =>
    (not_le_of_gt hgh) (by simpa only [hgi, hgj] using hgroup hji)
  exact ⟨n, hn, i, j, hij, hi, hj, by simpa only [hgi, hgj] using hlo,
    by simpa only [hgi, hgj] using hhi⟩


/-- The finite arithmetic and geometric conclusion of the 145-group sieve. -/
theorem three_le_max_gap_of_group_prime_moments {r k : ℕ}
    (hr : 2 ≤ r) (s : Fin r → ℕ) (hs : StrictMono s)
    (hfirst : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin r, 1 / (s i : ℝ) = 1)
    (A : IntegerTemplate k) (group : Fin k → Fin 145) (hgroup : Monotone group)
    (t : Finset ℕ) (w : ℕ → ℝ) (S : ℝ) (hS : 0 < S)
    (hM : 100000 ≤ s ⟨r - 1, by omega⟩)
    (hedge : ∀ i j, i < j → 39 ≤ (group j).val - (group i).val →
      (group j).val - (group i).val ≤ 106 →
      (389999 / 10000 : ℝ) ≤ (A.edgeDifference i j : ℝ) / S ∧
      (A.edgeDifference i j : ℝ) / S ≤ (1060001 / 10000 : ℝ))
    (hscale : ∀ n ∈ t,
      (38997 / 1000 : ℝ) ≤ (A.modulus * n : ℝ) / (S * s ⟨r - 1, by omega⟩) ∧
      (A.modulus * n : ℝ) / (S * s ⟨r - 1, by omega⟩) ≤ (38999 / 1000 : ℝ))
    (hheight : ∀ j, (A.point j : ℝ) / S ≤ (9 / 10000 : ℝ) * s ⟨r - 1, by omega⟩)
    (hobstruction : ∀ n ∈ t, ∀ i, (A.primeForm i n).Prime →
      B (s ⟨r - 1, by omega⟩ / A.primeForm i n) < A.primeForm i n)
    (hw : ∀ n ∈ t, 0 ≤ w n)
    (hpositive : 0 < groupFirstMoment t w (primeGroupCount A group))
    (hratio : 145 * (∑ n ∈ t, w n) * groupSecondMoment t w (primeGroupCount A group) /
      groupFirstMoment t w (primeGroupCount A group) ^ 2 ≤ groupMomentRatioBound) :
    3 ≤ max_gap r s := by
  obtain ⟨n, hn, i, j, hij, hi, hj, hlo, hhi⟩ :=
    exists_prime_good_edge_of_moments A group hgroup t w hw hpositive hratio
  obtain ⟨hdl, hdu⟩ := hedge i j hij hlo hhi
  obtain ⟨hnl, hnu⟩ := hscale n hn
  obtain ⟨hzl, hzu⟩ := Template145.edgeLeft_window A hij n _ S hS hM hdl hdu hnl hnu (hheight j)
  have hfirst_bound := first_denominator_le_div_exp_add_one hr hs hfirst hsum
  apply three_le_max_gap_of_template_edge hr s hs hfirst hsum A hij n
    (by exact_mod_cast hfirst_bound.trans hzl.le) hzu hi hj
    (hobstruction n hn i hi) (hobstruction n hn j hj)

end Erdos287.ClassicalDI.Moments145
