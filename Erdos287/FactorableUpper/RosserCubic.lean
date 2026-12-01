import Erdos287.FactorableUpper.RosserSupport

/-! Exact cubic prefix characterization of the constructed Rosser strings. -/

open Finset
open scoped Classical

namespace Erdos287.FactorableUpper

open Chen.LinearSieve

/-- The alternating cubic conditions with the product of the previously
selected primes retained as an accumulator. -/
def cubicString (D c : ℝ) (upper : Bool) : List ℕ → Prop
  | [] => True
  | p :: ps => (upper = true → c * (p : ℝ) ^ 3 < D) ∧
      cubicString D (c * p) (!upper) ps

theorem cubicString_scale (D c p : ℝ) (hp : 0 < p) (upper : Bool) (ps : List ℕ) :
    cubicString (D / p) c upper ps ↔ cubicString D (p * c) upper ps := by
  induction ps generalizing c upper with
  | nil => simp [cubicString]
  | cons q qs ih =>
    simp only [cubicString]
    rw [ih]
    have hm : p * (c * q) = p * c * q := by ring
    rw [hm]
    constructor
    · rintro ⟨h, hqs⟩
      refine ⟨?_, hqs⟩
      intro hu
      have hh := (lt_div_iff₀ hp).mp (h hu)
      nlinarith only [hh]
    · rintro ⟨h, hqs⟩
      refine ⟨?_, hqs⟩
      intro hu
      apply (lt_div_iff₀ hp).mpr
      nlinarith only [h hu]

theorem mem_rosserTerms_nil_iff (P : Finset ℕ) (z : ℕ) (upper : Bool) (D : ℝ) :
    [] ∈ rosserTerms P z upper D ↔ ¬(upper = false ∧ D ≤ (z : ℝ) ^ 2) := by
  rw [rosserTerms]
  split_ifs with hstop
  · simp [hstop]
  · simp [hstop]

theorem mem_rosserTerms_cons_iff (P : Finset ℕ) (z : ℕ) (upper : Bool) (D : ℝ)
    (p : ℕ) (ps : List ℕ) :
    p :: ps ∈ rosserTerms P z upper D ↔
      ¬(upper = false ∧ D ≤ (z : ℝ) ^ 2) ∧ p ∈ P ∧ p < z ∧
        ps ∈ rosserTerms P p (!upper) (D / p) := by
  rw [rosserTerms]
  split_ifs with hstop
  · simp [hstop]
  · constructor
    · intro h
      rcases List.mem_cons.mp h with he | h
      · cases he
      · rcases List.mem_flatMap.mp h with ⟨q, hq, hqs⟩
        split_ifs at hqs with hqP
        · rcases List.mem_map.mp hqs with ⟨qs, hchild, he⟩
          have hqp : (q : ℕ) = p := List.cons.inj he |>.1
          have hqps : qs = ps := List.cons.inj he |>.2
          subst qs
          subst p
          exact ⟨hstop, hqP, q.isLt, hchild⟩
        · simp at hqs
    · rintro ⟨_, hpP, hpz, hps⟩
      apply List.mem_cons.mpr
      right
      apply List.mem_flatMap.mpr
      refine ⟨⟨p, hpz⟩, by simp, ?_⟩
      simp only [hpP, ↓reduceIte]
      exact List.mem_map.mpr ⟨ps, hps, rfl⟩

/-- Exact membership before converting the alternating accumulator to
prefix products. It applies to both recursion branches. -/
theorem mem_rosserTerms_iff_cubicString (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (z : ℕ) (upper : Bool) (D : ℝ) (ps : List ℕ) :
    ps ∈ rosserTerms P z upper D ↔
      ¬(upper = false ∧ D ≤ (z : ℝ) ^ 2) ∧
      ps.Pairwise (· > ·) ∧ (∀ p ∈ ps, p ∈ P ∧ p < z) ∧ cubicString D 1 upper ps := by
  induction z using Nat.strong_induction_on generalizing upper D ps with
  | h z ih =>
    cases ps with
    | nil => simp [mem_rosserTerms_nil_iff, cubicString]
    | cons p ps =>
      rw [mem_rosserTerms_cons_iff]
      constructor
      · rintro ⟨hactive, hpP, hpz, hps⟩
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hpP).pos
        rcases (ih p hpz (!upper) (D / p) ps).mp hps with ⟨hc, hpair, hmem, hcubic⟩
        have hhead : upper = true → (p : ℝ) ^ 3 < D := by
          intro hu
          subst upper
          simp only [Bool.not_true, true_and] at hc
          have hh : (p : ℝ) ^ 2 < D / p := lt_of_not_ge hc
          have hh' := (lt_div_iff₀ hp0).mp hh
          nlinarith only [hh']
        refine ⟨hactive, List.pairwise_cons.mpr ⟨fun q hq => (hmem q hq).2, hpair⟩, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨hpP, hpz⟩
          · exact ⟨(hmem q hq).1, ((hmem q hq).2.trans hpz)⟩
        · simp only [cubicString, one_mul]
          exact ⟨hhead, by simpa only [mul_one] using
            (cubicString_scale D 1 p hp0 (!upper) ps).mp hcubic⟩
      · rintro ⟨hactive, hpair, hmem, hcubic⟩
        have hpP := (hmem p (by simp)).1
        have hpz := (hmem p (by simp)).2
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hpP).pos
        rcases List.pairwise_cons.mp hpair with ⟨hdesc, hpair⟩
        simp only [cubicString, one_mul] at hcubic
        refine ⟨hactive, hpP, hpz, (ih p hpz (!upper) (D / p) ps).mpr ⟨?_, hpair, ?_, ?_⟩⟩
        · rintro ⟨hu, hstop⟩
          have hu' : upper = true := by cases upper <;> simp_all
          have hh := hcubic.1 hu'
          have hh' := (div_le_iff₀ hp0).mp hstop
          nlinarith only [hh, hh']
        · intro q hq
          exact ⟨(hmem q (by simp [hq])).1, hdesc q hq⟩
        · exact (cubicString_scale D 1 p hp0 (!upper) ps).mpr (by simpa only [mul_one] using hcubic.2)

/-- Cubic tests occur at zero-based even indices on an upper branch and
at odd indices on a lower branch. -/
def cubicParity (upper : Bool) (i : ℕ) : Prop := if upper then Even i else Odd i

theorem cubicParity_zero (upper : Bool) : cubicParity upper 0 ↔ upper = true := by
  cases upper <;> simp [cubicParity]

theorem cubicParity_succ (upper : Bool) (i : ℕ) :
    cubicParity upper (i + 1) ↔ cubicParity (!upper) i := by
  cases upper <;> simp [cubicParity, Nat.even_add_one, Nat.odd_add_one]

/-- Convert the accumulated-product recursion into the exact cubic
inequality at every tested prefix. -/
theorem cubicString_iff_prefix (D c : ℝ) (upper : Bool) (ps : List ℕ) :
    cubicString D c upper ps ↔
      ∀ (i : ℕ) (hi : i < ps.length), cubicParity upper i →
        c * ((ps.take i).prod : ℝ) * (ps[i] : ℝ) ^ 3 < D := by
  induction ps generalizing c upper with
  | nil => simp [cubicString]
  | cons p ps ih =>
    simp only [cubicString]
    constructor
    · rintro ⟨hhead, htail⟩ i hi hpar
      cases i with
      | zero =>
        simpa only [List.take_zero, List.prod_nil, Nat.cast_one, mul_one,
          List.getElem_cons_zero] using hhead ((cubicParity_zero upper).mp hpar)
      | succ i =>
        have hi' : i < ps.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi
        have hh := (ih (c * p) (!upper)).mp htail i hi'
          ((cubicParity_succ upper i).mp hpar)
        simpa only [List.take_succ_cons, List.prod_cons, Nat.cast_mul,
          List.getElem_cons_succ, mul_assoc] using hh
    · intro h
      refine ⟨?_, (ih (c * p) (!upper)).mpr ?_⟩
      · intro hu
        have hh := h 0 (by simp) ((cubicParity_zero upper).mpr hu)
        simpa only [List.take_zero, List.prod_nil, Nat.cast_one, mul_one,
          List.getElem_cons_zero] using hh
      · intro i hi hpar
        have hh := h (i + 1) (by simp only [List.length_cons]; omega)
          ((cubicParity_succ upper i).mpr hpar)
        simpa only [List.take_succ_cons, List.prod_cons, Nat.cast_mul,
          List.getElem_cons_succ, mul_assoc] using hh

/-- Exact cubic characterization of every term of the actual upper
Rosser weight. Indices start at zero, so the cubic tests are the even ones. -/
theorem mem_rosserTerms_upper_iff (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (z : ℕ) (D : ℝ) (ps : List ℕ) :
    ps ∈ rosserTerms P z true D ↔
      ps.Pairwise (· > ·) ∧ (∀ p ∈ ps, p ∈ P ∧ p < z) ∧
      ∀ (i : ℕ) (hi : i < ps.length), Even i →
        ((ps.take i).prod : ℝ) * (ps[i] : ℝ) ^ 3 < D := by
  rw [mem_rosserTerms_iff_cubicString P hP]
  simp only [Bool.true_eq_false, false_and, not_false_eq_true, true_and,
    cubicString_iff_prefix, cubicParity, ↓reduceIte, one_mul]

end Erdos287.FactorableUpper
