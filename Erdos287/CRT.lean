import Erdos287.Template

/-! Prime-power compatibility and the bounded CRT translation of template points. -/

namespace Erdos287

/-- Merge local prime-power conditions into one positive translation bounded by `Q`. -/
theorem exists_bounded_translation {ι : Type*} (a d : ι → ℕ) {Q : ℕ}
    (hQ : 0 < Q) (hd : ∀ i, 0 < d i) (hdQ : ∀ i, d i ∣ Q)
    (hlocal : ∀ p ∈ Q.primeFactors, ∃ r : ℕ,
      ∀ i, p ^ (d i).factorization p ∣ r + a i) :
    ∃ t : ℕ, 0 < t ∧ t ≤ Q ∧ ∀ i, d i ∣ t + a i := by
  classical
  let residue (p : ℕ) : ℕ :=
    if hp : p ∈ Q.primeFactors then (hlocal p hp).choose else 0
  let modulus (p : ℕ) : ℕ := p ^ Q.factorization p
  have hmod : ∀ p ∈ Q.primeFactors, modulus p ≠ 0 := by
    intro p hp
    exact pow_ne_zero _ (Nat.mem_primeFactors.mp hp).1.ne_zero
  have hcop : Set.Pairwise (↑Q.primeFactors : Set ℕ)
      (fun p q => (modulus p).Coprime (modulus q)) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
      (Nat.mem_primeFactors.mp hq).1).mpr hpq).pow _ _
  let x := Nat.chineseRemainderOfFinset residue modulus Q.primeFactors hmod hcop
  have hxlt : (x : ℕ) < Q := by
    have h := Nat.chineseRemainderOfFinset_lt_prod residue modulus hmod hcop
    change (x : ℕ) < ∏ p ∈ Q.primeFactors, p ^ Q.factorization p at h
    rw [← Nat.prod_primeFactors_pow_factorization hQ.ne'] at h
    exact h
  let t : ℕ := if (x : ℕ) = 0 then Q else x
  have htpos : 0 < t := by dsimp [t]; split_ifs with hx <;> omega
  have htle : t ≤ Q := by dsimp [t]; split_ifs <;> omega
  have htx : t ≡ (x : ℕ) [MOD Q] := by
    dsimp [t]
    split_ifs with hx
    · rw [hx]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl Q)
    · exact Nat.ModEq.refl _
  refine ⟨t, htpos, htle, fun i => ?_⟩
  apply (Nat.dvd_iff_prime_pow_dvd_dvd (t + a i) (d i)).mpr
  intro p e hp hpe
  by_cases he : e = 0
  · simp [he]
  have hpd : p ∣ d i := (dvd_pow_self p he).trans hpe
  have hpQ : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, hpd.trans (hdQ i), hQ.ne'⟩
  have hval : (d i).factorization p ≤ Q.factorization p :=
    (Nat.factorization_le_iff_dvd (hd i).ne' hQ.ne').mpr (hdQ i) p
  have hsmall : p ^ (d i).factorization p ∣ modulus p := Nat.pow_dvd_pow p hval
  have hmodQ : modulus p ∣ Q := Nat.ordProj_dvd Q p
  have htr : t ≡ residue p [MOD p ^ (d i).factorization p] :=
    ((htx.of_dvd hmodQ).trans (x.property p hpQ)).of_dvd hsmall
  have hresidue : p ^ (d i).factorization p ∣ residue p + a i := by
    simpa only [residue, dite_eq_left hpQ] using (hlocal p hpQ).choose_spec i
  have hdiv : p ^ (d i).factorization p ∣ t + a i :=
    Nat.modEq_zero_iff_dvd.mp
      ((htr.add_right (a i)).trans (Nat.modEq_zero_iff_dvd.mpr hresidue))
  exact (Nat.pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization (hd i).ne').mp hpe)).trans hdiv

/-- Pairwise compatibility on overlapping moduli supplies each local residue. -/
theorem local_translation_of_compatibility {ι : Type*} [Fintype ι]
    (a d : ι → ℕ)
    (hcompat : ∀ i j, a i ≡ a j [MOD Nat.gcd (d i) (d j)]) (p : ℕ)
    (hp : p.Prime) :
    ∃ r : ℕ, ∀ i, p ^ (d i).factorization p ∣ r + a i := by
  classical
  by_cases hι : Nonempty ι
  · let : Nonempty ι := hι
    obtain ⟨j, _, hmax⟩ := Finset.univ.exists_max_image
      (fun i => (d i).factorization p) Finset.univ_nonempty
    let m := p ^ (d j).factorization p
    let r := m * (a j + 1) - a j
    have hm : 0 < m := pow_pos hp.pos _
    have hja : a j ≤ m * (a j + 1) := by nlinarith
    have hbase : m ∣ r + a j := by
      dsimp [r]
      rw [Nat.sub_add_cancel hja]
      exact dvd_mul_right _ _
    refine ⟨r, fun i => ?_⟩
    have hle : (d i).factorization p ≤ (d j).factorization p := hmax i (Finset.mem_univ i)
    have hsmall : p ^ (d i).factorization p ∣ m := Nat.pow_dvd_pow p hle
    have hgcd : p ^ (d i).factorization p ∣ Nat.gcd (d i) (d j) :=
      Nat.dvd_gcd (Nat.ordProj_dvd (d i) p) (hsmall.trans (Nat.ordProj_dvd (d j) p))
    exact Nat.modEq_zero_iff_dvd.mp
      ((((hcompat i j).of_dvd hgcd).add_left r).trans
        (Nat.modEq_zero_iff_dvd.mpr (hsmall.trans hbase)))
  · exact ⟨0, fun i => (hι ⟨i⟩).elim⟩

/-- Bounded CRT for a finite family of compatible, possibly overlapping moduli. -/
theorem exists_bounded_translation_of_compatibility {ι : Type*} [Fintype ι]
    (a d : ι → ℕ) {Q : ℕ} (hQ : 0 < Q)
    (hd : ∀ i, 0 < d i) (hdQ : ∀ i, d i ∣ Q)
    (hcompat : ∀ i j, a i ≡ a j [MOD Nat.gcd (d i) (d j)]) :
    ∃ t : ℕ, 0 < t ∧ t ≤ Q ∧ ∀ i, d i ∣ t + a i :=
  exists_bounded_translation a d hQ hd hdQ
    (fun p hp => local_translation_of_compatibility a d hcompat p (Nat.mem_primeFactors.mp hp).1)

/-- A prime supported on at most one edge imposes one compatible condition. -/
theorem local_translation_of_unique_edge {ι : Type*} (a d : ι → ℕ)
    {p : ℕ} (hp : p.Prime)
    (hunique : ∀ i j, p ∣ d i → p ∣ d j → i = j) :
    ∃ r : ℕ, ∀ i, p ^ (d i).factorization p ∣ r + a i := by
  classical
  by_cases hex : ∃ i, p ∣ d i
  · obtain ⟨j, hj⟩ := hex
    let m := p ^ (d j).factorization p
    let r := m * (a j + 1) - a j
    have hm : 0 < m := pow_pos hp.pos _
    have hbase : m ∣ r + a j := by
      dsimp [r]
      rw [Nat.sub_add_cancel (show a j ≤ m * (a j + 1) by nlinarith)]
      exact dvd_mul_right _ _
    refine ⟨r, fun i => ?_⟩
    by_cases hi : p ∣ d i
    · simpa only [hunique i j hi hj] using hbase
    · simp [Nat.factorization_eq_zero_of_not_dvd hi]
  · exact ⟨0, fun i => by
      simp [Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ d i from fun hi => hex ⟨i, hi⟩)]⟩

/-- A compatible finite point configuration yields the arithmetic CRT template. -/
theorem exists_integerTemplate_of_local_conditions {k Q : ℕ} (h : Fin k → ℕ)
    (hinc : StrictMono h) (hQ : 0 < Q)
    (hdQ : ∀ i j, i < j → h j - h i ∣ Q)
    (hlocal : ∀ p ∈ Q.primeFactors, ∃ r : ℕ,
      ∀ i j, i < j → p ^ (h j - h i).factorization p ∣ r + h i) :
    ∃ A : IntegerTemplate k, ∃ t : ℕ,
      0 < t ∧ t ≤ Q ∧ ∀ i, A.point i = t + h i := by
  let Edge := {ij : Fin k × Fin k // ij.1 < ij.2}
  obtain ⟨t, ht, htQ, htd⟩ := exists_bounded_translation
    (fun e : Edge => h e.val.1) (fun e : Edge => h e.val.2 - h e.val.1) hQ
    (fun e => Nat.sub_pos_of_lt (hinc e.property))
    (fun e => hdQ _ _ e.property)
    (by
      intro p hp
      obtain ⟨r, hr⟩ := hlocal p hp
      exact ⟨r, fun e => hr _ _ e.property⟩)
  let A : IntegerTemplate k := {
    point := fun i => t + h i
    positive := fun i => by omega
    increasing := fun _ _ hij => Nat.add_lt_add_left (hinc hij) t
    difference_dvd := fun i j hij => by
      simpa only [Nat.add_sub_add_left] using htd (⟨(i, j), hij⟩ : Edge) }
  exact ⟨A, t, ht, htQ, fun _ => rfl⟩

/-- The source construction: small-prime divisibility and unique large-prime edges. -/
theorem exists_integerTemplate_of_prime_conditions {k Q P : ℕ} (h : Fin k → ℕ)
    (hinc : StrictMono h) (hQ : 0 < Q)
    (hdQ : ∀ i j, i < j → h j - h i ∣ Q)
    (hsmall : ∀ p ∈ Q.primeFactors, p ≤ P → ∀ i j, i < j →
      p ^ (h j - h i).factorization p ∣ h i)
    (hlarge : ∀ p ∈ Q.primeFactors, P < p →
      ∀ i j l m, i < j → l < m → p ∣ h j - h i → p ∣ h m - h l → i = l ∧ j = m) :
    ∃ A : IntegerTemplate k, ∃ t : ℕ,
      0 < t ∧ t ≤ Q ∧ ∀ i, A.point i = t + h i := by
  apply exists_integerTemplate_of_local_conditions h hinc hQ hdQ
  intro p hp
  by_cases hpP : p ≤ P
  · exact ⟨0, fun i j hij => by simpa only [zero_add] using hsmall p hp hpP i j hij⟩
  · let Edge := {ij : Fin k × Fin k // ij.1 < ij.2}
    obtain ⟨r, hr⟩ := local_translation_of_unique_edge
      (fun e : Edge => h e.val.1) (fun e : Edge => h e.val.2 - h e.val.1)
      (Nat.mem_primeFactors.mp hp).1 (by
        intro e f he hf
        obtain ⟨hi, hj⟩ := hlarge p hp (by omega) _ _ _ _ e.property f.property he hf
        exact Subtype.ext (Prod.ext hi hj))
    exact ⟨r, fun i j hij => hr (⟨(i, j), hij⟩ : Edge)⟩

end Erdos287
