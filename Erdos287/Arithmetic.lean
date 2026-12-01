import Mathlib

namespace Erdos287

/-- Integer numerator of the reciprocal sum on `{1, …, K}`. -/
def B (K : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 K, Nat.lcmUpto K / j

@[simp] theorem B_zero : B 0 = 0 := by simp [B]

@[simp] theorem B_one : B 1 = 1 := by norm_num [B, Nat.lcmUpto]

/-- Enlarging the cofactor range only enlarges the reciprocal numerator. -/
theorem B_mono : Monotone B := by
  intro K L hKL
  have hdiv : Nat.lcmUpto K ∣ Nat.lcmUpto L := by
    apply Finset.lcm_dvd
    intro j hj
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hKL⟩)
  have hle := Nat.le_of_dvd (Nat.lcmUpto_pos L) hdiv
  calc
    B K ≤ ∑ j ∈ Finset.Icc 1 K, Nat.lcmUpto L / j := by
      exact Finset.sum_le_sum fun j _ => Nat.div_le_div_right hle
    _ ≤ B L := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun j hj => Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hKL⟩
      · exact fun _ _ _ => Nat.zero_le _

/-- A basic size bound for the obstruction numerator. -/
theorem B_le_mul_lcmUpto (K : ℕ) : B K ≤ K * Nat.lcmUpto K := by
  calc
    B K ≤ ∑ _j ∈ Finset.Icc 1 K, Nat.lcmUpto K :=
      Finset.sum_le_sum fun j _ => Nat.div_le_self _ _
    _ = K * Nat.lcmUpto K := by simp [Nat.card_Icc]

/-- A factorial bound using only the divisibility property of the least common multiple. -/
theorem B_le_mul_factorial (K : ℕ) : B K ≤ K * K.factorial :=
  (B_le_mul_lcmUpto K).trans (Nat.mul_le_mul_left K
    (Nat.le_of_dvd (Nat.factorial_pos K) (Nat.lcmUpto_dvd_factorial K)))

/-- Rationals with a numerator divisible by p and a denominator prime to p. -/
private def localZero (p : ℕ) (hp : p.Prime) : AddSubgroup ℚ where
  carrier := {x | ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ x * b = p * a}
  zero_mem' := ⟨0, 1, hp.not_dvd_one, by simp⟩
  add_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨c, d, hd, hy⟩
    refine ⟨a * d + c * b, b * d, fun h => (hp.dvd_mul.mp h).elim hb hd, ?_⟩
    push_cast
    linear_combination (d : ℚ) * hx + (b : ℚ) * hy
  neg_mem' := by
    rintro x ⟨a, b, hb, hx⟩
    exact ⟨-a, b, hb, by push_cast; linear_combination -hx⟩

private theorem localZero_nat {p t : ℕ} (hp : p.Prime)
    (h : (t : ℚ) ∈ localZero p hp) : p ∣ t := by
  obtain ⟨a, b, hb, h⟩ := h
  have h' : (t : ℤ) * b = p * a := by exact_mod_cast h
  have hd : (p : ℤ) ∣ (t * b : ℕ) := ⟨a, by exact_mod_cast h'⟩
  exact (hp.dvd_mul.mp (by exact_mod_cast hd)).resolve_right hb

private theorem lower_layer {p e n L : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h : ¬ p ^ e ∣ n) : (p : ℚ)^e * L / n ∈ localZero p hp := by
  obtain ⟨j, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hj : j < e := by
    by_contra! hh
    exact h (dvd_mul_of_dvd_left (pow_dvd_pow p hh) b)
  obtain ⟨i, hi⟩ : ∃ i, e = j + 1 + i := ⟨e - (j + 1), by omega⟩
  have hb0 : b ≠ 0 := fun h0 => hb (h0 ▸ dvd_zero _)
  refine ⟨(p : ℤ)^i * L, b, hb, ?_⟩
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
  rw [hi, pow_add, pow_succ]
  push_cast
  field_simp

/-- The numerator of the contribution of the multiples of p^e vanishes modulo p. -/
theorem topLayer {S : Finset ℕ} {p e L : ℕ} (hp : p.Prime) (he : 0 < e)
    (hS : ∀ n ∈ S, n ≠ 0) (hsum : ∑ n ∈ S, (n : ℚ)⁻¹ = 1)
    (hL : ∀ n ∈ S, p^e ∣ n → n / p^e ∣ L) :
    p ∣ ∑ n ∈ S.filter (fun n => p^e ∣ n), L / (n / p^e) := by
  let H := localZero p hp
  let f := fun (n : ℕ) => (p : ℚ)^e * L / n
  have htotal : ∑ n ∈ S, f n = (p : ℚ)^e * L := by
    simp only [f, div_eq_mul_inv, ← Finset.mul_sum, hsum, mul_one]
  have hall : (p : ℚ)^e * L ∈ H := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    exact ⟨(p : ℤ)^j * L, 1, hp.not_dvd_one, by push_cast; rw [pow_succ]; ring⟩
  have hout : ∑ n ∈ S.filter (fun n => ¬p^e ∣ n), f n ∈ H :=
    H.sum_mem fun n hn => lower_layer hp (hS n (Finset.mem_filter.mp hn).1)
      (Finset.mem_filter.mp hn).2
  have htop : ∑ n ∈ S.filter (fun n => p^e ∣ n), f n ∈ H := by
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun n => p^e ∣ n) f
    rw [htotal] at hsplit
    rw [eq_sub_of_add_eq hsplit]
    exact H.sub_mem hall hout
  apply localZero_nat hp
  push_cast
  convert htop using 2
  rename_i n hn
  obtain ⟨hnS, hd⟩ := Finset.mem_filter.mp hn
  have hdiv := hL n hnS hd
  have hpe : 0 < p^e := pow_pos hp.pos _
  have hnd : n / p^e ≠ 0 := fun hz => hS n hnS (by simpa [hz] using (Nat.div_mul_cancel hd).symm)
  rw [Nat.cast_div hdiv (by exact_mod_cast hnd)]
  dsimp [f]
  rw [Nat.cast_div hd (by exact_mod_cast hpe.ne')]
  push_cast
  field_simp

/-- An interval-wide certificate, valid for powers as well as primes. -/
theorem forbiddenPower {S : Finset ℕ} {p e U : ℕ} (hp : p.Prime) (he : 0 < e)
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ U) (hsum : ∑ n ∈ S, (n : ℚ)⁻¹ = 1)
    (bound : B (U / p^e) < p) :
    ∀ n ∈ S, ¬p^e ∣ n := by
  let d := p^e
  let J := Finset.Icc 1 (U / d)
  let L := Nat.lcmUpto (U / d)
  let T := S.filter (fun n => d ∣ n)
  have hj {n} (hm : n ∈ S) (hd : d ∣ n) : n / d ∈ J := by
    refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right (hS _ hm).2⟩
    have : n / d ≠ 0 := fun hz => (hS _ hm).1.ne' (by simpa [hz] using (Nat.div_mul_cancel hd).symm)
    exact Nat.pos_of_ne_zero this
  have hL {j} (h : j ∈ J) : j ∣ L := Finset.dvd_lcm h
  have hdiv : p ∣ ∑ n ∈ T, L / (n / d) :=
    topLayer hp he (fun n hn => (hS n hn).1.ne') hsum
      (fun _ hm hd => hL (hj hm hd))
  have hinj : Set.InjOn (fun n => n / d) (↑T : Set ℕ) := by
    intro a ha b hb h
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    simpa [Nat.div_mul_cancel ha', Nat.div_mul_cancel hb'] using congrArg (· * d) h
  have hle : (∑ n ∈ T, L / (n / d)) ≤ ∑ j ∈ J, L / j := by
    rw [← Finset.sum_image (f := fun j => L / j) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j h
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h
      exact hj (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
    · exact fun _ _ _ => Nat.zero_le _
  intro n hn hd
  have hpos : 0 < ∑ a ∈ T, L / (a / d) := by
    apply Finset.sum_pos
    · intro a ha
      have hj' := hj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
      exact Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos _) (hL hj')) (Finset.mem_Icc.mp hj').1
    · exact ⟨n, Finset.mem_filter.mpr ⟨hn, hd⟩⟩
  exact (Nat.not_le_of_lt (lt_of_le_of_lt hle bound)) (Nat.le_of_dvd hpos hdiv)

/-- A prime exceeding the local reciprocal numerator divides no denominator. -/
theorem forbiddenPrime {S : Finset ℕ} {p M : ℕ} (hp : p.Prime)
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ M) (hsum : ∑ n ∈ S, (n : ℚ)⁻¹ = 1)
    (bound : B (M / p) < p) :
    ∀ n ∈ S, ¬ p ∣ n := by
  simpa only [pow_one] using forbiddenPower (e := 1) hp Nat.zero_lt_one hS hsum
    (by simpa only [pow_one] using bound)

/-- The same obstruction with a uniform upper bound on the cofactor. -/
theorem forbiddenPrime_of_quotient_le {S : Finset ℕ} {p M K : ℕ} (hp : p.Prime)
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ M) (hsum : ∑ n ∈ S, (n : ℚ)⁻¹ = 1)
    (hK : M / p ≤ K) (bound : B K < p) :
    ∀ n ∈ S, ¬ p ∣ n :=
  forbiddenPrime hp hS hsum ((B_mono hK).trans_lt bound)

/-- A number divisible by a forbidden prime is missing from the denominator set. -/
theorem not_mem_of_forbiddenPrime {S : Finset ℕ} {p M z : ℕ} (hp : p.Prime)
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ M) (hsum : ∑ n ∈ S, (n : ℚ)⁻¹ = 1)
    (bound : B (M / p) < p) (hpz : p ∣ z) : z ∉ S := by
  exact fun hz => forbiddenPrime hp hS hsum bound z hz hpz

end Erdos287
