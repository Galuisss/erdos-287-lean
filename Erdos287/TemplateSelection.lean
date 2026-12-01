import Erdos287.TemplateOrders

/-! Finite counting for the large-prime part of the integer template. -/

namespace Erdos287

open Finset

/-- Equal-length arithmetic progressions, parametrized by their finite sample index. -/
def progressionPoint {k N : ℕ} (a : Fin k → ℕ) (C : ℕ)
    (ω : Fin k → Fin N) (i : Fin k) : ℕ := a i + C * (ω i).val

private theorem progression_index_modEq {a C p x y : ℕ}
    (hcop : p.Coprime C) (h : a + C * x ≡ a + C * y [MOD p]) :
    x ≡ y [MOD p] :=
  Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_left_cancel' a h)

/-- Two constraints whose free endpoints are distinct have the expected square counting bound.
The quotient modulo `p` at each endpoint, together with all other coordinates, determines a sample. -/
theorem card_two_progression_collisions {k N p C : ℕ} (a : Fin k → ℕ)
    (hcop : p.Coprime C) (u v x y : Fin k)
    (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) :
    Fintype.card {ω : Fin k → Fin N //
      progressionPoint a C ω u ≡ progressionPoint a C ω x [MOD p] ∧
      progressionPoint a C ω v ≡ progressionPoint a C ω y [MOD p]} ≤
      (N / p + 1) ^ 2 * N ^ (k - 2) := by
  classical
  let Rest := {i : Fin k // i ≠ u ∧ i ≠ v}
  let Bad := {ω : Fin k → Fin N //
      progressionPoint a C ω u ≡ progressionPoint a C ω x [MOD p] ∧
      progressionPoint a C ω v ≡ progressionPoint a C ω y [MOD p]}
  let encode : Bad → (Rest → Fin N) × Fin (N / p + 1) × Fin (N / p + 1) :=
    fun ω => (fun i => ω.val i.val,
      ⟨(ω.val u).val / p, Nat.lt_succ_of_le (Nat.div_le_div_right (ω.val u).isLt.le)⟩,
      ⟨(ω.val v).val / p, Nat.lt_succ_of_le (Nat.div_le_div_right (ω.val v).isLt.le)⟩)
  have hinj : Function.Injective encode := by
    intro ω τ heq
    have hrest : ∀ i, i ≠ u → i ≠ v → ω.val i = τ.val i := by
      intro i hiu hiv
      exact congrFun (congrArg Prod.fst heq) (⟨i, hiu, hiv⟩ : Rest)
    have huq : (ω.val u).val / p = (τ.val u).val / p :=
      congrArg (fun z => z.2.1.val) heq
    have hvq : (ω.val v).val / p = (τ.val v).val / p :=
      congrArg (fun z => z.2.2.val) heq
    have hu : ω.val u = τ.val u := by
      apply Fin.ext
      have hm : (ω.val u).val ≡ (τ.val u).val [MOD p] := by
        apply progression_index_modEq hcop
        have hmid : progressionPoint a C ω.val x ≡ progressionPoint a C τ.val u [MOD p] := by
          simpa only [progressionPoint, hrest x hxu hxv] using τ.property.1.symm
        exact ω.property.1.trans hmid
      have hω := Nat.mod_add_div (ω.val u).val p
      have hτ := Nat.mod_add_div (τ.val u).val p
      rw [huq, hm] at hω
      omega
    have hv : ω.val v = τ.val v := by
      apply Fin.ext
      have hm : (ω.val v).val ≡ (τ.val v).val [MOD p] := by
        apply progression_index_modEq hcop
        have hmid : progressionPoint a C ω.val y ≡ progressionPoint a C τ.val v [MOD p] := by
          simpa only [progressionPoint, hrest y hyu hyv] using τ.property.2.symm
        exact ω.property.2.trans hmid
      have hω := Nat.mod_add_div (ω.val v).val p
      have hτ := Nat.mod_add_div (τ.val v).val p
      rw [hvq, hm] at hω
      omega
    apply Subtype.ext
    funext i
    by_cases hiu : i = u
    · simpa only [hiu] using hu
    by_cases hiv : i = v
    · simpa only [hiv] using hv
    exact hrest i hiu hiv
  have hrestcard : Fintype.card Rest = k - 2 := by
    change Fintype.card {i : Fin k // i ≠ u ∧ i ≠ v} = k - 2
    simp_rw [← not_or]
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq_or_eq_of_ne huv]
    simp
  have hbound := Fintype.card_le_of_injective encode hinj
  simpa only [Fintype.card_prod, Fintype.card_fun, hrestcard, Fintype.card_fin,
    pow_two, mul_assoc, mul_comm, mul_left_comm] using hbound

/-- For two different ordered edges, sharing an endpoint still costs two independent constraints. -/
theorem card_distinct_edge_collisions {k N p C : ℕ} (a : Fin k → ℕ)
    (hcop : p.Coprime C) (i j l m : Fin k)
    (hij : i < j) (hlm : l < m) (hne : (i, j) ≠ (l, m)) :
    Fintype.card {ω : Fin k → Fin N //
      progressionPoint a C ω i ≡ progressionPoint a C ω j [MOD p] ∧
      progressionPoint a C ω l ≡ progressionPoint a C ω m [MOD p]} ≤
      (N / p + 1) ^ 2 * N ^ (k - 2) := by
  classical
  let Bad := {ω : Fin k → Fin N //
      progressionPoint a C ω i ≡ progressionPoint a C ω j [MOD p] ∧
      progressionPoint a C ω l ≡ progressionPoint a C ω m [MOD p]}
  have bound (u v x y : Fin k) (huv : u ≠ v)
      (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
      (hmap : ∀ ω : Bad,
        progressionPoint a C ω.val u ≡ progressionPoint a C ω.val x [MOD p] ∧
        progressionPoint a C ω.val v ≡ progressionPoint a C ω.val y [MOD p]) :
      Fintype.card Bad ≤ (N / p + 1) ^ 2 * N ^ (k - 2) := by
    exact (Fintype.card_le_of_injective
      (fun ω : Bad => (⟨ω.val, hmap ω⟩ : {ω : Fin k → Fin N //
        progressionPoint a C ω u ≡ progressionPoint a C ω x [MOD p] ∧
        progressionPoint a C ω v ≡ progressionPoint a C ω y [MOD p]}))
      (by
        intro ω τ h
        apply Subtype.ext
        simpa only [Subtype.mk.injEq] using h)).trans
      (card_two_progression_collisions a hcop u v x y huv hxu hxv hyu hyv)
  change Fintype.card Bad ≤ _
  by_cases hil : i = l
  · subst l
    apply bound j m i i (by intro h; exact hne (by simp [h]))
      (by omega) (by omega) (by omega) (by omega)
    exact fun ω => ⟨ω.property.1.symm, ω.property.2.symm⟩
  by_cases hjm : j = m
  · subst m
    apply bound i l j j hil (by omega) (by omega) (by omega) (by omega)
    exact fun ω => ω.property
  by_cases hjl : j = l
  · subst l
    apply bound i m j j (by omega) (by omega) (by omega) (by omega) (by omega)
    exact fun ω => ⟨ω.property.1, ω.property.2.symm⟩
  by_cases him : i = m
  · subst m
    apply bound j l i i (by omega) (by omega) (by omega) (by omega) (by omega)
    exact fun ω => ⟨ω.property.1.symm, ω.property.2⟩
  apply bound j m i l hjm (by omega) him (Ne.symm hjl) (by omega)
  exact fun ω => ⟨ω.property.1.symm, ω.property.2.symm⟩

/-- The finite union bound, stated without probability measures. -/
theorem exists_avoiding_of_sum_card_lt {Ω E : Type*} [Fintype Ω] [Fintype E]
    (bad : E → Ω → Prop) [∀ e, DecidablePred (bad e)]
    (h : ∑ e, Fintype.card {ω // bad e ω} < Fintype.card Ω) :
    ∃ ω, ∀ e, ¬bad e ω := by
  classical
  by_contra! hn
  let encode : Ω → (e : E) × {ω // bad e ω} :=
    fun ω => ⟨(hn ω).choose, ω, (hn ω).choose_spec⟩
  have hi : Function.Injective encode := by
    intro ω τ heq
    exact congrArg (fun z : (e : E) × {ω // bad e ω} => z.2.val) heq
  have hc := Fintype.card_le_of_injective encode hi
  rw [Fintype.card_sigma] at hc
  omega

/-- Finite uniform selection in arithmetic progressions. The numerical hypothesis is the
explicit sum of the modular fibre bounds, rather than a hypothesis about good configurations. -/
theorem exists_progression_selection {k N C : ℕ} (hk : 2 ≤ k) (hN : 0 < N)
    (a : Fin k → ℕ) (primes : Finset ℕ)
    (hcop : ∀ p ∈ primes, p.Coprime C)
    (hbudget : k ^ 4 * (∑ p ∈ primes, (N / p + 1) ^ 2) < N ^ 2) :
    ∃ ω : Fin k → Fin N, ∀ p ∈ primes, ∀ i j l m, i < j → l < m →
      progressionPoint a C ω i ≡ progressionPoint a C ω j [MOD p] →
      progressionPoint a C ω l ≡ progressionPoint a C ω m [MOD p] →
      i = l ∧ j = m := by
  classical
  let I := (Fin k × Fin k) × (Fin k × Fin k)
  let E := I × {p // p ∈ primes}
  let bad : E → (Fin k → Fin N) → Prop := fun e ω =>
    e.1.1.1 < e.1.1.2 ∧ e.1.2.1 < e.1.2.2 ∧ e.1.1 ≠ e.1.2 ∧
    progressionPoint a C ω e.1.1.1 ≡ progressionPoint a C ω e.1.1.2 [MOD e.2.val] ∧
    progressionPoint a C ω e.1.2.1 ≡ progressionPoint a C ω e.1.2.2 [MOD e.2.val]
  have hc (e : E) : Fintype.card {ω // bad e ω} ≤
      (N / e.2.val + 1) ^ 2 * N ^ (k - 2) := by
    by_cases he : e.1.1.1 < e.1.1.2 ∧ e.1.2.1 < e.1.2.2 ∧ e.1.1 ≠ e.1.2
    · have hm : Fintype.card {ω // bad e ω} ≤ Fintype.card {ω : Fin k → Fin N //
          progressionPoint a C ω e.1.1.1 ≡ progressionPoint a C ω e.1.1.2 [MOD e.2.val] ∧
          progressionPoint a C ω e.1.2.1 ≡ progressionPoint a C ω e.1.2.2 [MOD e.2.val]} :=
        Fintype.card_subtype_mono _ _ (fun _ h => ⟨h.2.2.2.1, h.2.2.2.2⟩)
      refine hm.trans ?_
      exact card_distinct_edge_collisions a (hcop _ e.2.property)
        _ _ _ _ he.1 he.2.1 he.2.2
    · have hz : Fintype.card {ω // bad e ω} = 0 := by
        exact Fintype.card_eq_zero_iff.mpr
          ⟨fun ω => he ⟨ω.property.1, ω.property.2.1, ω.property.2.2.1⟩⟩
      simp [hz]
  have hsum : (∑ e : E, (N / e.2.val + 1) ^ 2 * N ^ (k - 2)) =
      k ^ 4 * (∑ p ∈ primes, (N / p + 1) ^ 2) * N ^ (k - 2) := by
    have hpSum : (∑ p : primes, (N / p.val + 1) ^ 2) =
        ∑ p ∈ primes, (N / p + 1) ^ 2 :=
      Finset.sum_coe_sort primes (fun p : ℕ => (N / p + 1) ^ 2)
    rw [Fintype.sum_prod_type]
    change (∑ _ : I, ∑ p : primes, (N / p.val + 1) ^ 2 * N ^ (k - 2)) = _
    simp only [← Finset.sum_mul, hpSum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
    simp only [I, Fintype.card_prod, Fintype.card_fin]
    ring
  have htotal : (∑ e : E, Fintype.card {ω // bad e ω}) <
      Fintype.card (Fin k → Fin N) := by
    apply (Finset.sum_le_sum (fun e _ => hc e)).trans_lt
    rw [hsum]
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hpow : k = 2 + (k - 2) := by omega
    conv_rhs => rw [hpow, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hbudget (pow_pos hN _)
  obtain ⟨ω, hω⟩ := exists_avoiding_of_sum_card_lt bad htotal
  refine ⟨ω, fun p hp i j l m hij hlm hi hl => ?_⟩
  by_contra he
  apply hω (((i, j), (l, m)), ⟨p, hp⟩)
  exact ⟨hij, hlm, fun h => he (Prod.mk.inj h), hi, hl⟩

/-- The elementary reciprocal-square bound pays for all possible common prime divisors. -/
theorem sum_progression_fibre_bounds {P U N : ℕ} (hP : 0 < P) (hPU : P ≤ U)
    (s : Finset ℕ) (hs : s ⊆ Ioc P U) :
    ((∑ p ∈ s, (N / p + 1) ^ 2 : ℕ) : ℝ) ≤
      2 * (N : ℝ) ^ 2 / (P : ℝ) + 2 * U := by
  have hpoint (p : ℕ) (hp : p ∈ Ioc P U) :
      (((N / p + 1) ^ 2 : ℕ) : ℝ) ≤
        2 * (N : ℝ) ^ 2 * ((p : ℝ) ^ 2)⁻¹ + 2 := by
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (hP.trans (mem_Ioc.mp hp).1))
    have hd : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
    have hd0 : (0 : ℝ) ≤ (N / p : ℕ) := Nat.cast_nonneg _
    have hratio : 0 ≤ (N : ℝ) / p := by positivity
    have hx : (((N / p + 1) ^ 2 : ℕ) : ℝ) ≤ ((N : ℝ) / p + 1) ^ 2 := by
      push_cast
      nlinarith
    have hid : 2 * (N : ℝ) ^ 2 * ((p : ℝ) ^ 2)⁻¹ = 2 * ((N : ℝ) / p) ^ 2 := by
      field_simp
    exact hx.trans (by rw [hid]; nlinarith [sq_nonneg ((N : ℝ) / p - 1)])
  have hsum : (∑ p ∈ Ioc P U, ((p : ℝ) ^ 2)⁻¹) ≤ (P : ℝ)⁻¹ :=
    (sum_Ioc_inv_sq_le_sub hP.ne' hPU).trans (sub_le_self _ (by positivity))
  calc
    ((∑ p ∈ s, (N / p + 1) ^ 2 : ℕ) : ℝ) =
        ∑ p ∈ s, (((N / p + 1) ^ 2 : ℕ) : ℝ) := by norm_cast
    _ ≤ ∑ p ∈ Ioc P U, (((N / p + 1) ^ 2 : ℕ) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ Ioc P U, (2 * (N : ℝ) ^ 2 * ((p : ℝ) ^ 2)⁻¹ + 2) :=
      sum_le_sum hpoint
    _ = 2 * (N : ℝ) ^ 2 * (∑ p ∈ Ioc P U, ((p : ℝ) ^ 2)⁻¹) + 2 * (U - P : ℕ) := by
      rw [sum_add_distrib, ← mul_sum]
      simp [Nat.card_Ioc, mul_comm]
    _ ≤ 2 * (N : ℝ) ^ 2 * (P : ℝ)⁻¹ + 2 * U := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hsum (by positivity)
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le U P) (by norm_num)
    _ = _ := by rw [div_eq_mul_inv]

/-- Small-prime cutoff in the source construction. -/
def templateSelectionCutoff (k : ℕ) : ℕ := 16 * k ^ 4

/-- Exactly `S₀/(200C)` sample indices at every point. -/
def templateSelectionCount (k C V : ℕ) : ℕ := 50000 * k ^ 4 * C * (V + 1)

/-- The source scale `S₀`. -/
def templateSelectionScale (k C V : ℕ) : ℕ := 10000000 * k ^ 4 * C ^ 2 * (V + 1)

/-- All sampled differences are bounded by `U₀`. -/
def templateSelectionDiameter (k C V : ℕ) : ℕ := templateSelectionScale k C V * (V + 1)

/-- Even counting all `k⁴` ordered edge quadruples leaves total bad proportion at most `133/1000`. -/
theorem template_selection_budget {k C V : ℕ} (hk : 2 ≤ k) (hC : 0 < C)
    (s : Finset ℕ)
    (hs : s ⊆ Ioc (templateSelectionCutoff k) (templateSelectionDiameter k C V)) :
    k ^ 4 * (∑ p ∈ s, (templateSelectionCount k C V / p + 1) ^ 2) <
      templateSelectionCount k C V ^ 2 := by
  have hk0 : 0 < k := by omega
  have hP : 0 < templateSelectionCutoff k := by
    dsimp [templateSelectionCutoff]
    positivity
  have hPU : templateSelectionCutoff k ≤ templateSelectionDiameter k C V := by
    dsimp [templateSelectionCutoff, templateSelectionDiameter, templateSelectionScale]
    calc
      16 * k ^ 4 ≤ 10000000 * k ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 10000000 * k ^ 4 * C ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos hC _)
      _ ≤ 10000000 * k ^ 4 * C ^ 2 * (V + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ 10000000 * k ^ 4 * C ^ 2 * (V + 1) * (V + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hsumb := sum_progression_fibre_bounds hP hPU s hs
    (N := templateSelectionCount k C V)
  have hid : (k : ℝ) ^ 4 *
      (2 * (templateSelectionCount k C V : ℝ) ^ 2 / templateSelectionCutoff k +
        2 * templateSelectionDiameter k C V) =
      (133 / 1000 : ℝ) * (templateSelectionCount k C V : ℝ) ^ 2 := by
    dsimp [templateSelectionCount, templateSelectionCutoff,
      templateSelectionDiameter, templateSelectionScale]
    push_cast
    field_simp
    ring
  have hN : 0 < (templateSelectionCount k C V : ℝ) := by
    dsimp [templateSelectionCount]
    positivity
  have hstrict : (k : ℝ) ^ 4 *
      ((∑ p ∈ s, (templateSelectionCount k C V / p + 1) ^ 2 : ℕ) : ℝ) <
      (templateSelectionCount k C V : ℝ) ^ 2 := by
    calc
      _ ≤ (k : ℝ) ^ 4 *
          (2 * (templateSelectionCount k C V : ℝ) ^ 2 / templateSelectionCutoff k +
            2 * templateSelectionDiameter k C V) :=
        mul_le_mul_of_nonneg_left hsumb (by positivity)
      _ = _ := hid
      _ < _ := by nlinarith [sq_pos_of_pos hN]
  exact_mod_cast hstrict

/-- An explicit starting point of the prescribed congruence class just above `b`. -/
def progressionStart (b r C : ℕ) : ℕ := C * (b / C + 1) + r % C

theorem progressionStart_bounds {b r C : ℕ} (hC : 0 < C) :
    b < progressionStart b r C ∧ progressionStart b r C < b + 2 * C := by
  have hb := Nat.mod_add_div b C
  have hbm := Nat.mod_lt b hC
  have hrm := Nat.mod_lt r hC
  dsimp [progressionStart]
  simp only [Nat.mul_add, Nat.mul_one]
  constructor <;> omega

theorem progressionStart_modEq (b r C : ℕ) : progressionStart b r C ≡ r [MOD C] := by
  simp [progressionStart, Nat.ModEq, Nat.add_mod]

theorem progression_sample_bounds {b r C N : ℕ} (hC : 0 < C) (hN : 0 < N)
    (t : Fin N) : b < progressionStart b r C + C * t.val ∧
      progressionStart b r C + C * t.val ≤ b + 2 * C * N := by
  obtain ⟨hb, ha⟩ := progressionStart_bounds (b := b) (r := r) hC
  have ht := Nat.mul_le_mul_left C (Nat.succ_le_of_lt t.isLt)
  have hCN : C ≤ C * N := Nat.le_mul_of_pos_right C hN
  constructor <;> nlinarith

theorem templateSelectionScale_div (k C V : ℕ) :
    templateSelectionScale k C V / 100 = 2 * C * templateSelectionCount k C V := by
  have h : templateSelectionScale k C V =
      (2 * C * templateSelectionCount k C V) * 100 := by
    dsimp [templateSelectionScale, templateSelectionCount]
    ring
  rw [h]
  omega

/-- Source-parameter selection, retaining the location, residue, and large-prime edge conditions. -/
theorem exists_template_point_selection {k V : ℕ} (hk : 2 ≤ k)
    (v : Fin k → ℕ) (hvinc : StrictMono v) (hv : ∀ i, v i ≤ V) :
    let R := (templateSelectionCutoff k).factorial
    let C := R ^ (k + 1)
    let S₀ := templateSelectionScale k C V
    let U₀ := templateSelectionDiameter k C V
    ∃ h : Fin k → ℕ, StrictMono h ∧ (∀ i, 0 < h i) ∧
      (∀ i, S₀ * v i ≤ h i ∧ h i ≤ S₀ * v i + S₀ / 100) ∧
      (∀ i, h i ≡ R ^ (i.val + 1) [MOD C]) ∧ (∀ i, h i ≤ U₀) ∧
      ∀ p, p.Prime → templateSelectionCutoff k < p →
        ∀ i j l m, i < j → l < m → p ∣ h j - h i → p ∣ h m - h l →
          i = l ∧ j = m := by
  classical
  let R := (templateSelectionCutoff k).factorial
  let C := R ^ (k + 1)
  let S₀ := templateSelectionScale k C V
  let U₀ := templateSelectionDiameter k C V
  let N := templateSelectionCount k C V
  let primes := (Ioc (templateSelectionCutoff k) U₀).filter Nat.Prime
  let a : Fin k → ℕ := fun i => progressionStart (S₀ * v i) (R ^ (i.val + 1)) C
  have hk0 : 0 < k := by omega
  have hR : 0 < R := Nat.factorial_pos _
  have hC : 0 < C := pow_pos hR _
  have hN : 0 < N := by dsimp [N, templateSelectionCount]; positivity
  have hS : 0 < S₀ := by dsimp [S₀, templateSelectionScale]; positivity
  have hcop : ∀ p ∈ primes, p.Coprime C := by
    intro p hp
    obtain ⟨hpint, hprime⟩ := mem_filter.mp hp
    exact (hprime.coprime_factorial_of_lt (mem_Ioc.mp hpint).1).pow_right _
  have hbudget : k ^ 4 * (∑ p ∈ primes, (N / p + 1) ^ 2) < N ^ 2 :=
    template_selection_budget hk hC primes (filter_subset _ _)
  obtain ⟨ω, hω⟩ := exists_progression_selection hk hN a primes hcop hbudget
  let h : Fin k → ℕ := progressionPoint a C ω
  have hwindow (i : Fin k) : S₀ * v i < h i ∧ h i ≤ S₀ * v i + S₀ / 100 := by
    have hi := progression_sample_bounds (b := S₀ * v i) (r := R ^ (i.val + 1)) hC hN (ω i)
    simpa only [h, progressionPoint, a, S₀, templateSelectionScale_div] using hi
  have hinc : StrictMono h := by
    intro i j hij
    have hbase : S₀ * v i + S₀ ≤ S₀ * v j := by
      calc
        _ = S₀ * (v i + 1) := by ring
        _ ≤ S₀ * v j := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (hvinc hij))
    have hslt : S₀ / 100 < S₀ := Nat.div_lt_self hS (by norm_num)
    have hi := (hwindow i).2
    have hj := (hwindow j).1
    omega
  have hbound (i : Fin k) : h i ≤ U₀ := by
    have hi := (hwindow i).2
    have hv' := Nat.mul_le_mul_left S₀ (hv i)
    have hdiv : S₀ / 100 ≤ S₀ := Nat.div_le_self _ _
    change h i ≤ S₀ * (V + 1)
    nlinarith
  refine ⟨h, hinc, fun i => lt_of_le_of_lt (Nat.zero_le _) (hwindow i).1,
    fun i => ⟨(hwindow i).1.le, (hwindow i).2⟩, ?_, hbound, ?_⟩
  · intro i
    change a i + C * (ω i).val ≡ R ^ (i.val + 1) [MOD C]
    simpa only [Nat.add_modulus_mul_modEq_iff] using
      progressionStart_modEq (S₀ * v i) (R ^ (i.val + 1)) C
  · intro p hp hpP i j l m hij hlm hdij hdlm
    have hpU : p ≤ U₀ :=
      (Nat.le_of_dvd (Nat.sub_pos_of_lt (hinc hij)) hdij).trans
        ((Nat.sub_le _ _).trans (hbound j))
    have hpmem : p ∈ primes := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpP, hpU⟩, hp⟩
    exact hω p hpmem i j l m hij hlm
      ((Nat.modEq_iff_dvd' (hinc hij).le).mpr hdij)
      ((Nat.modEq_iff_dvd' (hinc hlm).le).mpr hdlm)

end Erdos287
