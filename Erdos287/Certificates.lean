import Erdos287.Arithmetic
import Erdos287.Intervals
import Erdos287.Template

/-! Consecutive prime obstructions imply the required denominator gap. -/

namespace Erdos287

theorem three_le_max_gap_of_prime_obstructions {r z p q : ℕ}
    (hr : 2 ≤ r) (s : Fin r → ℕ) (hs : StrictMono s)
    (hfirst : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin r, 1 / (s i : ℝ) = 1)
    (hleft : s ⟨0, by omega⟩ ≤ z)
    (hright : z + 1 ≤ s ⟨r - 1, by omega⟩)
    (hp : p.Prime) (hq : q.Prime)
    (hBp : B (s ⟨r - 1, by omega⟩ / p) < p)
    (hBq : B (s ⟨r - 1, by omega⟩ / q) < q)
    (hpz : p ∣ z) (hqz : q ∣ z + 1) :
    3 ≤ max_gap r s := by
  have hbounds : ∀ n ∈ denominators s,
      0 < n ∧ n ≤ s ⟨r - 1, by omega⟩ := by
    intro n hn
    have hb := denominators_bounds (show 0 < r by omega) hs hn
    exact ⟨by omega, hb.2⟩
  have hsumQ : ∑ n ∈ denominators s, (n : ℚ)⁻¹ = 1 := by
    rw [sum_denominators_reciprocals_rat hs]
    simpa only [one_div] using (sum_reciprocals_rat_iff_real s).mpr hsum
  exact three_le_max_gap_of_consecutive_omissions hr s hleft hright
    (not_mem_of_forbiddenPrime hp hbounds hsumQ hBp hpz)
    (not_mem_of_forbiddenPrime hq hbounds hsumQ hBq hqz)

theorem three_le_max_gap_of_template_edge {r k : ℕ}
    (hr : 2 ≤ r) (s : Fin r → ℕ) (hs : StrictMono s)
    (hfirst : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin r, 1 / (s i : ℝ) = 1)
    (A : IntegerTemplate k) {i j : Fin k} (hij : i < j) (n : ℕ)
    (hleft : s ⟨0, by omega⟩ ≤ A.edgeLeft i j n)
    (hright : A.edgeLeft i j n + 1 ≤ s ⟨r - 1, by omega⟩)
    (hp : (A.primeForm i n).Prime) (hq : (A.primeForm j n).Prime)
    (hBp : B (s ⟨r - 1, by omega⟩ / A.primeForm i n) < A.primeForm i n)
    (hBq : B (s ⟨r - 1, by omega⟩ / A.primeForm j n) < A.primeForm j n) :
    3 ≤ max_gap r s :=
  three_le_max_gap_of_prime_obstructions hr s hs hfirst hsum hleft hright
    hp hq hBp hBq (A.primeForm_dvd_edgeLeft hij n) (A.primeForm_dvd_edgeRight hij n)

end Erdos287
