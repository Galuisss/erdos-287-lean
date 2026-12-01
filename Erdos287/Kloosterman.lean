import Erdos287.Kloosterman.SquareModulus
import Erdos287.Kloosterman.CompleteWeil

/-!
# Complete Kloosterman sums for the dispersion argument

The finite arithmetic closure is adapted from goldbach-lean at commit
`9d4c3a4010d42aedd9e7231bf94386019cfffccc` (Apache-2.0).
Its provenance and exact scope are recorded in `Kloosterman/README.md`.
-/

noncomputable section

namespace Erdos287.Kloosterman

/-- `S(a,b;q)`, with both frequencies represented in the actual residue ring. -/
def sum (q : ℕ) [NeZero q] (a b : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ,
    ZMod.stdAddChar (a * (u : ZMod q) + b * (↑u⁻¹ : ZMod q))

theorem sum_intCast (q : ℕ) [NeZero q] (a b : ℤ) :
    sum q (a : ZMod q) (b : ZMod q) = completeKloosterman q (a : ZMod q) b := by
  exact (completeKloosterman_eq_sum_units q (a : ZMod q) b).symm

theorem sum_eq_completeKloosterman (q : ℕ) [NeZero q] (a b : ZMod q) :
    sum q a b = completeKloosterman q a (b.val : ℤ) := by
  rw [completeKloosterman_eq_sum_units]
  simp [sum]

/-- The change of variable by a unit used before the two-cusp trace formula. -/
theorem sum_mul_unit (q : ℕ) [NeZero q] (a b : ZMod q) (v : (ZMod q)ˣ) :
    sum q (a * (v : ZMod q)) b = sum q a (b * (v : ZMod q)) := by
  unfold sum
  apply Fintype.sum_equiv (Equiv.mulLeft v)
  intro u
  change ZMod.stdAddChar ((a * (v : ZMod q)) * (u : ZMod q) +
      b * (↑u⁻¹ : ZMod q)) =
    ZMod.stdAddChar (a * (↑(v * u) : ZMod q) +
      (b * (v : ZMod q)) * (↑((v * u)⁻¹) : ZMod q))
  simp only [Units.val_mul, mul_inv_rev]
  congr 1
  have hv : (v : ZMod q) * (↑v⁻¹ : ZMod q) = 1 := by
    exact_mod_cast v.val_inv
  linear_combination -(b * (↑u⁻¹ : ZMod q)) * hv

/-- Twisted CRT, without unit assumptions on either frequency. -/
theorem sum_crt (m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n) (a b : ℤ) :
    sum (m * n) (a : ZMod (m * n)) (b : ZMod (m * n)) =
      sum m ((a * m.gcdB n : ℤ) : ZMod m) ((b * m.gcdB n : ℤ) : ZMod m) *
      sum n ((a * m.gcdA n : ℤ) : ZMod n) ((b * m.gcdA n : ℤ) : ZMod n) := by
  simpa only [sum_intCast] using completeKloosterman_crt m n h a b

/-- A quadratic congruence over a prime field has at most two roots. -/
theorem quadratic_roots_card_le_two (p : ℕ) [Fact p.Prime]
    (a b : ZMod p) (ha : a ≠ 0) :
    (Finset.univ.filter fun v : ZMod p ↦ a * v ^ 2 = b).card ≤ 2 := by
  classical
  let s := Finset.univ.filter fun v : ZMod p ↦ a * v ^ 2 = b
  change s.card ≤ 2
  by_cases hs : s.Nonempty
  · obtain ⟨v, hv⟩ := hs
    have hv' : a * v ^ 2 = b := (Finset.mem_filter.mp hv).2
    refine (Finset.card_le_card (show s ⊆ {v, -v} from ?_)).trans Finset.card_le_two
    intro u hu
    have hu' : a * u ^ 2 = b := (Finset.mem_filter.mp hu).2
    have he : u ^ 2 = v ^ 2 := mul_left_cancel₀ ha (hu'.trans hv'.symm)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (sq_eq_sq_iff_eq_or_eq_neg.mp he)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- Primitive prime-square cancellation, including `p = 2`. -/
theorem completeKloosterman_prime_square_norm_le (p : ℕ) [Fact p.Prime]
    (a b : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    ‖completeKloosterman (p * p) (a : ZMod (p * p)) b‖ ≤ 2 * (p : ℝ) := by
  have ha' : (a : ZMod p) ≠ 0 := by
    intro hz
    exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz)
  have hroots := quadratic_roots_card_le_two p (a : ZMod p) (b : ZMod p) ha'
  refine (completeKloosterman_square_modulus_norm_le_roots p a b).trans ?_
  have hroots' : ((Finset.univ.filter fun v : ZMod p ↦
      (a : ZMod p) * v ^ 2 = (b : ZMod p)).card : ℝ) ≤ 2 := by
    exact_mod_cast hroots
  nlinarith [mul_le_mul_of_nonneg_left hroots' (show (0 : ℝ) ≤ p by positivity)]

/-- The prime Weil bound for arbitrary residue-ring frequencies. -/
theorem sum_prime_weil (p : ℕ) [Fact p.Prime] (a b : ZMod p)
    (hprimitive : a ≠ 0 ∨ b ≠ 0) :
    ‖sum p a b‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
  rw [sum_intCast]
  apply completeKloosterman_prime_primitive_weil p a b
  rcases hprimitive with ha | hb
  · exact Or.inl (fun h ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr h))
  · exact Or.inr (fun h ↦ hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr h))

/-- Explicit logarithmic completion bound for a prime modulus and a unit frequency. -/
theorem incompleteReciprocal_prime_norm_le (p : ℕ) [Fact p.Prime]
    (d A : ℤ) (L : ℕ) (hL : L ≤ p) (hd : ¬ (p : ℤ) ∣ d) :
    ‖incompleteReciprocal p d A L‖ ≤
      (3 + 2 * Real.log p) * (2 * Real.sqrt (p : ℝ)) := by
  apply incompleteReciprocal_norm_le_log d A L hL
  intro m
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective m
  exact completeKloosterman_prime_primitive_weil p a d (Or.inr hd)

/-- Weil's divisor/gcd bound for every positive modulus. -/
theorem sum_weil (q : ℕ) [NeZero q] (a b : ZMod q) :
    ‖sum q a b‖ ≤ (q.divisors.card : ℝ) *
      Real.sqrt (q.gcd (a.val.gcd b.val)) * Real.sqrt q := by
  rw [sum_eq_completeKloosterman]
  simpa only [Int.natAbs_natCast] using
    completeKloosterman_weil_zmod q a (b.val : ℤ)

/-- Completion with all constants visible, valid for every positive modulus. -/
theorem incompleteReciprocal_norm_le_weil (q : ℕ) [NeZero q]
    (d A : ℤ) (L : ℕ) (hL : L ≤ q) :
    ‖incompleteReciprocal q d A L‖ ≤ (3 + 2 * Real.log q) *
      ((q.divisors.card : ℝ) * Real.sqrt (q.gcd d.natAbs) * Real.sqrt q) := by
  apply incompleteReciprocal_norm_le_log d A L hL
  intro m
  refine (completeKloosterman_weil_zmod q m d).trans ?_
  have hg : q.gcd (m.val.gcd d.natAbs) ≤ q.gcd d.natAbs :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left d.natAbs (NeZero.pos q))
      (Nat.dvd_gcd (Nat.gcd_dvd_left q _) ((Nat.gcd_dvd_right q _).trans
        (Nat.gcd_dvd_right m.val d.natAbs)))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hg))
      (by positivity)) (by positivity)

end Erdos287.Kloosterman
