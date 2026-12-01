import Erdos287.Certificates
import Erdos287.Geometry
import Erdos287.Moments

/-! Finite prime counts connect the sieve moments to template edges. -/

namespace Erdos287

namespace IntegerTemplate

variable {k : ℕ} (A : IntegerTemplate k)

/-- Number of prime affine forms in one group at one sieve variable. -/
def primeGroupCount (group : Fin k → Fin 26) (n : ℕ) (g : Fin 26) : ℝ := by
  classical
  exact (((Finset.univ.filter (fun i => group i = g)).filter
    (fun i => (A.primeForm i n).Prime)).card : ℝ)

theorem primeGroupCount_nonneg (group : Fin k → Fin 26) (n : ℕ) (g : Fin 26) :
    0 ≤ A.primeGroupCount group n g := by
  classical
  unfold primeGroupCount
  positivity

theorem primeGroupCount_pos_iff (group : Fin k → Fin 26) (n : ℕ) (g : Fin 26) :
    0 < A.primeGroupCount group n g ↔
      ∃ i : Fin k, group i = g ∧ (A.primeForm i n).Prime := by
  classical
  simp [primeGroupCount, Finset.card_pos, Finset.nonempty_def]

/-- The aggregate moment bound selects two actual prime forms on a good edge. -/
theorem exists_prime_good_edge_of_moments (group : Fin k → Fin 26)
    (hgroup : Monotone group) (t : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ n ∈ t, 0 ≤ w n)
    (hfirst : 0 < groupFirstMoment t w (A.primeGroupCount group))
    (hratio : 26 * (∑ n ∈ t, w n) * groupSecondMoment t w (A.primeGroupCount group) /
      groupFirstMoment t w (A.primeGroupCount group) ^ 2 ≤ groupMomentRatioBound) :
    ∃ n ∈ t, ∃ i j : Fin k, i < j ∧
      (A.primeForm i n).Prime ∧ (A.primeForm j n).Prime ∧
      7 ≤ (group j).val - (group i).val ∧ (group j).val - (group i).val ≤ 19 := by
  obtain ⟨n, hn, g, h, hg, hh, hlo, hhi⟩ :=
    exists_good_group_pair_of_ratio t w (A.primeGroupCount group) hw
      (fun n _ g => A.primeGroupCount_nonneg group n g) hfirst hratio
  obtain ⟨i, hgi, hi⟩ := (A.primeGroupCount_pos_iff group n g).mp hg
  obtain ⟨j, hgj, hj⟩ := (A.primeGroupCount_pos_iff group n h).mp hh
  have hgh : g < h := by change g.val < h.val; omega
  have hij : i < j := lt_of_not_ge fun hji =>
    (not_le_of_gt hgh) (by simpa only [hgi, hgj] using hgroup hji)
  exact ⟨n, hn, i, j, hij, hi, hj, by simpa only [hgi, hgj] using hlo,
    by simpa only [hgi, hgj] using hhi⟩

end IntegerTemplate

/-- The finite arithmetic and geometric conclusion of the 26-group sieve. -/
theorem three_le_max_gap_of_group_prime_moments {r k : ℕ}
    (hr : 2 ≤ r) (s : Fin r → ℕ) (hs : StrictMono s)
    (hfirst : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin r, 1 / (s i : ℝ) = 1)
    (A : IntegerTemplate k) (group : Fin k → Fin 26) (hgroup : Monotone group)
    (t : Finset ℕ) (w : ℕ → ℝ) (S : ℝ) (hS : 0 < S)
    (hM : 100000 ≤ s ⟨r - 1, by omega⟩)
    (hedge : ∀ i j, i < j → 7 ≤ (group j).val - (group i).val →
      (group j).val - (group i).val ≤ 19 →
      (69999 / 10000 : ℝ) ≤ (A.edgeDifference i j : ℝ) / S ∧
      (A.edgeDifference i j : ℝ) / S ≤ (190001 / 10000 : ℝ))
    (hscale : ∀ n ∈ t,
      (6997 / 1000 : ℝ) ≤ (A.modulus * n : ℝ) / (S * s ⟨r - 1, by omega⟩) ∧
      (A.modulus * n : ℝ) / (S * s ⟨r - 1, by omega⟩) ≤ (6999 / 1000 : ℝ))
    (hheight : ∀ j, (A.point j : ℝ) / S ≤ (9 / 10000 : ℝ) * s ⟨r - 1, by omega⟩)
    (hobstruction : ∀ n ∈ t, ∀ i, (A.primeForm i n).Prime →
      B (s ⟨r - 1, by omega⟩ / A.primeForm i n) < A.primeForm i n)
    (hw : ∀ n ∈ t, 0 ≤ w n)
    (hpositive : 0 < groupFirstMoment t w (A.primeGroupCount group))
    (hratio : 26 * (∑ n ∈ t, w n) * groupSecondMoment t w (A.primeGroupCount group) /
      groupFirstMoment t w (A.primeGroupCount group) ^ 2 ≤ groupMomentRatioBound) :
    3 ≤ max_gap r s := by
  obtain ⟨n, hn, i, j, hij, hi, hj, hlo, hhi⟩ :=
    A.exists_prime_good_edge_of_moments group hgroup t w hw hpositive hratio
  obtain ⟨hdl, hdu⟩ := hedge i j hij hlo hhi
  obtain ⟨hnl, hnu⟩ := hscale n hn
  obtain ⟨hzl, hzu⟩ := A.edgeLeft_window hij n _ S hS hM hdl hdu hnl hnu (hheight j)
  have hfirst_bound := first_denominator_le_div_exp_add_one hr hs hfirst hsum
  apply three_le_max_gap_of_template_edge hr s hs hfirst hsum A hij n
    (by exact_mod_cast hfirst_bound.trans hzl.le) hzu hi hj
    (hobstruction n hn i hi) (hobstruction n hn j hj)

end Erdos287
