import Erdos287.ProgressionDivisors.Packing

/-! The explicit small-divisor majorant for every positive integer at a fixed scale. -/

namespace Erdos287.ProgressionDivisors

open scoped Classical

theorem small_prime_part_divisor {y X : ℝ} (hy : 1 < y) (m n : ℕ)
    (hn : 0 < n) (hnX : (n : ℝ) ≤ X) (hX : X < y ^ m)
    (l : List ℕ) (hl : ∀ p ∈ l, 1 ≤ p ∧ (p : ℝ) ≤ y) (hln : l.prod ∣ n) :
    ∃ d ∈ n.divisors, (d : ℝ) ≤ y ^ 2 ∧ l.prod.divisors.card ≤ d.divisors.card ^ m := by
  classical
  let S := n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y ^ 2)
  have hOne : 1 ∈ S := Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hn.ne', by
    norm_num only [Nat.cast_one]
    nlinarith⟩
  let A := S.sup' ⟨1, hOne⟩ (fun d => d.divisors.card)
  have hA : 1 ≤ A := by
    have hh := Finset.le_sup' (fun d => d.divisors.card) hOne
    simpa only [Nat.divisors_one, Finset.card_singleton] using hh
  obtain ⟨a, g, ha, hacap, hg, heq⟩ := bounded_chunks hy.le l hl
  have hag : a * g.prod ∣ n := heq ▸ hln
  have hadiv : a ∣ n := (Nat.dvd_mul_right a g.prod).trans hag
  have hgdiv : g.prod ∣ n := (Nat.dvd_mul_left g.prod a).trans hag
  have haS : a ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hadiv, hn.ne'⟩, hacap⟩
  have hτa : a.divisors.card ≤ A := Finset.le_sup' (fun d : ℕ => d.divisors.card) haS
  have hgS (b : ℕ) (hb : b ∈ g) : b ∈ S :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(List.dvd_prod hb).trans hgdiv, hn.ne'⟩, (hg b hb).2⟩
  have hτg : (g.map (fun b => b.divisors.card)).prod ≤ A ^ g.length := by
    apply (List.prod_le_pow_length _ A _).trans_eq
    · simp
    · intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      exact Finset.le_sup' (fun d : ℕ => d.divisors.card) (hgS c hc)
  have hglower : y ^ g.length ≤ (g.prod : ℝ) :=
    real_pow_length_le_nat_prod (by linarith) g (fun b hb => (hg b hb).1.le)
  have hgupper : (g.prod : ℝ) ≤ X := (by exact_mod_cast Nat.le_of_dvd hn hgdiv : (g.prod : ℝ) ≤ n).trans hnX
  have hgm : g.length + 1 ≤ m := by
    by_contra! hh
    have hml : m ≤ g.length := by omega
    have hpow := pow_le_pow_right₀ hy.le hml
    linarith
  have hsmall : l.prod.divisors.card ≤ A ^ m := by
    calc
      _ = (a * g.prod).divisors.card := by rw [heq]
      _ ≤ a.divisors.card * g.prod.divisors.card := card_divisors_mul_le _ _
      _ ≤ A * A ^ g.length := Nat.mul_le_mul hτa ((card_divisors_list_prod_le g).trans hτg)
      _ = A ^ (g.length + 1) := (pow_succ' A g.length).symm
      _ ≤ _ := pow_le_pow_right₀ hA hgm
  obtain ⟨d, hd, hAd⟩ := Finset.exists_mem_eq_sup' ⟨1, hOne⟩ (fun d => d.divisors.card)
  refine ⟨d, (Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2, ?_⟩
  simpa only [A, hAd] using hsmall

/-- Prime packing gives one actual divisor carrying the full small-prime divisor mass. -/
theorem exists_small_divisor_dominating {X α : ℝ} (hX : 2 ≤ X) (hα : 0 < α)
    (m n : ℕ) (hm : 4 / α < (m : ℝ)) (hn : 0 < n) (hnX : (n : ℝ) ≤ X) :
    ∃ d ∈ n.divisors, (d : ℝ) ≤ X ^ (α / 2) ∧
      (n.divisors.card : ℝ) ≤ (2 : ℝ) ^ (4 / α) * (d.divisors.card : ℝ) ^ m := by
  classical
  have hX1 : 1 < X := by linarith
  have hXpos : 0 < X := by linarith
  let y := X ^ (α / 4)
  have hy : 1 < y := Real.one_lt_rpow hX1 (by positivity)
  let l := n.primeFactorsList.filter (fun p : ℕ => decide ((p : ℝ) ≤ y))
  let b := n.primeFactorsList.filter (fun p : ℕ => !decide ((p : ℝ) ≤ y))
  have hsplit : l.prod * b.prod = n := by
    have hh := (List.filter_append_perm (fun p : ℕ => decide ((p : ℝ) ≤ y)) n.primeFactorsList).prod_eq
    simpa only [List.prod_append, Nat.prod_primeFactorsList hn.ne'] using hh
  have hldiv : l.prod ∣ n := hsplit ▸ Nat.dvd_mul_right l.prod b.prod
  have hbdiv : b.prod ∣ n := hsplit ▸ Nat.dvd_mul_left b.prod l.prod
  have hl : ∀ p ∈ l, 1 ≤ p ∧ (p : ℝ) ≤ y := by
    intro p hp
    have hh := List.mem_filter.mp hp
    exact ⟨(Nat.prime_of_mem_primeFactorsList hh.1).one_lt.le, by simpa only [decide_eq_true_eq] using hh.2⟩
  have hb : ∀ p ∈ b, y ≤ (p : ℝ) := by
    intro p hp
    have hh := (List.mem_filter.mp hp).2
    have hnot : ¬ (p : ℝ) ≤ y := by intro hle; simp [hle] at hh
    exact (lt_of_not_ge hnot).le
  have hbprime : ∀ p ∈ b, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hp).1
  have hbupper : (b.prod : ℝ) ≤ X := (by exact_mod_cast Nat.le_of_dvd hn hbdiv : (b.prod : ℝ) ≤ n).trans hnX
  have hby := real_pow_length_le_nat_prod (by linarith : 0 ≤ y) b hb
  have hblen : (b.length : ℝ) ≤ 4 / α := by
    have hh : X ^ ((α / 4) * b.length) ≤ X ^ (1 : ℝ) := by
      rw [Real.rpow_one, Real.rpow_mul_natCast hXpos.le]
      exact hby.trans hbupper
    have he := (Real.rpow_le_rpow_left_iff hX1).mp hh
    apply (le_div_iff₀ hα).mpr
    nlinarith only [he]
  have hym : X < y ^ m := by
    have he : (1 : ℝ) < (α / 4) * m := by
      have hh := (div_lt_iff₀ hα).mp hm
      nlinarith only [hh]
    have hh := (Real.rpow_lt_rpow_left_iff hX1).mpr he
    simpa only [Real.rpow_one, Real.rpow_mul_natCast hXpos.le] using hh
  obtain ⟨d, hd, hdcap, hτsmall⟩ := small_prime_part_divisor hy m n hn hnX hym l hl hldiv
  refine ⟨d, hd, ?_, ?_⟩
  · have hcap : y ^ 2 = X ^ (α / 2) := by
      dsimp [y]
      rw [← Real.rpow_mul_natCast hXpos.le]
      congr 1
      norm_num
      ring
    exact hdcap.trans_eq hcap
  · have hτn : n.divisors.card ≤ 2 ^ b.length * d.divisors.card ^ m := by
      rw [← hsplit]
      exact (card_divisors_mul_le _ _).trans
        ((Nat.mul_le_mul hτsmall (card_divisors_prime_list_le b hbprime)).trans_eq (mul_comm _ _))
    have hτn' : (n.divisors.card : ℝ) ≤ (2 : ℝ) ^ b.length * (d.divisors.card : ℝ) ^ m := by exact_mod_cast hτn
    exact hτn'.trans (mul_le_mul_of_nonneg_right
      (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hblen) (by positivity))

/-- The fully explicit pointwise divisor-power majorant used before CRT counting. -/
theorem divisor_pow_le_small_divisor_sum {X α : ℝ} (hX : 2 ≤ X) (hα : 0 < α)
    (m h n : ℕ) (hm : 4 / α < (m : ℝ)) (hn : 0 < n) (hnX : (n : ℝ) ≤ X) :
    (n.divisors.card : ℝ) ^ h ≤ (2 : ℝ) ^ (4 * h / α) *
      (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ X ^ (α / 2)),
        (d.divisors.card : ℝ) ^ (m * h)) := by
  obtain ⟨d, hd, hdcap, hdom⟩ := exists_small_divisor_dominating hX hα m n hm hn hnX
  calc
    _ ≤ ((2 : ℝ) ^ (4 / α) * (d.divisors.card : ℝ) ^ m) ^ h :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hdom h
    _ = (2 : ℝ) ^ (4 * h / α) * (d.divisors.card : ℝ) ^ (m * h) := by
      rw [mul_pow, ← pow_mul, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2
      ring
    _ ≤ _ := by
      have hs : (d.divisors.card : ℝ) ^ (m * h) ≤
          ∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ X ^ (α / 2)),
            (e.divisors.card : ℝ) ^ (m * h) :=
        Finset.single_le_sum
          (s := n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ X ^ (α / 2)))
          (f := fun e : ℕ => (e.divisors.card : ℝ) ^ (m * h))
          (fun _ _ => by positivity) (Finset.mem_filter.mpr ⟨hd, hdcap⟩)
      exact mul_le_mul_of_nonneg_left hs (by positivity)

end Erdos287.ProgressionDivisors
