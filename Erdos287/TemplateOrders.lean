import Erdos287.CRT

/-! Small-prime orders in the congruence classes used by the CRT template. -/

namespace Erdos287

theorem factorization_eq_of_modEq_prime_pow {a b p E : ℕ} (hp : p.Prime)
    (hb : b ≠ 0) (hmod : a ≡ b [MOD p ^ E]) (hE : b.factorization p < E) :
    a ≠ 0 ∧ a.factorization p = b.factorization p := by
  have ha : a ≠ 0 := by
    intro ha
    have hdiv : p ^ E ∣ b := (hmod.dvd_iff (dvd_refl _)).mp (by simp [ha])
    have := (hp.pow_dvd_iff_le_factorization hb).mp hdiv
    omega
  refine ⟨ha, ?_⟩
  apply le_antisymm
  · by_contra! hlt
    have hpow : p ^ (b.factorization p + 1) ∣ a :=
      (hp.pow_dvd_iff_le_factorization ha).mpr hlt
    exact Nat.pow_succ_factorization_not_dvd hb hp
      ((hmod.dvd_iff (Nat.pow_dvd_pow p hE)).mp hpow)
  · by_contra! hlt
    have hpow : p ^ (a.factorization p + 1) ∣ b :=
      (hp.pow_dvd_iff_le_factorization hb).mpr hlt
    exact Nat.pow_succ_factorization_not_dvd ha hp
      ((hmod.dvd_iff (Nat.pow_dvd_pow p (by omega))).mpr hpow)

/-- Unequal endpoint orders keep the entire prime-power part of their difference on the left. -/
theorem prime_power_part_sub_dvd_left {a b p : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a < b)
    (hne : a.factorization p ≠ b.factorization p) :
    p ^ (b - a).factorization p ∣ a := by
  have hdiff : b - a + a = b := Nat.sub_add_cancel hab.le
  have hsub : b - (b - a) = a := by omega
  have hval : (b - a).factorization p ≤ a.factorization p := by
    by_contra! hgt
    have hd : p ^ (a.factorization p + 1) ∣ b - a :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr hgt
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hbdiv : p ^ (a.factorization p + 1) ∣ b :=
        (hp.pow_dvd_iff_le_factorization hb).mpr hlt
      have := Nat.dvd_sub hbdiv hd
      rw [hsub] at this
      exact Nat.pow_succ_factorization_not_dvd ha hp this
    · have hd' : p ^ (b.factorization p + 1) ∣ b - a :=
        (Nat.pow_dvd_pow p (by omega : b.factorization p + 1 ≤ a.factorization p + 1)).trans hd
      have hadiv : p ^ (b.factorization p + 1) ∣ a :=
        (hp.pow_dvd_iff_le_factorization ha).mpr hlt
      have := dvd_add hd' hadiv
      rw [hdiff] at this
      exact Nat.pow_succ_factorization_not_dvd hb hp this
  exact (hp.pow_dvd_iff_le_factorization ha).mpr hval

/-- The chosen residues have distinct, explicitly known orders at every prime dividing `R`. -/
theorem template_point_order {k R p : ℕ} (h : Fin k → ℕ) (hp : p.Prime)
    (hR : R ≠ 0) (hpR : p ∣ R)
    (hresidue : ∀ i, h i ≡ R ^ (i.val + 1) [MOD R ^ (k + 1)]) (i : Fin k) :
    h i ≠ 0 ∧ (h i).factorization p = (i.val + 1) * R.factorization p := by
  have hv : 0 < R.factorization p :=
    (hp.dvd_iff_one_le_factorization hR).mp hpR
  have hmod : h i ≡ R ^ (i.val + 1) [MOD p ^ ((k + 1) * R.factorization p)] := by
    apply (hresidue i).of_dvd
    have hdiv := pow_dvd_pow_of_dvd (Nat.ordProj_dvd R p) (k + 1)
    simpa only [← pow_mul, Nat.mul_comm] using hdiv
  have hval : (R ^ (i.val + 1)).factorization p = (i.val + 1) * R.factorization p := by
    simp [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  obtain ⟨hi, hfac⟩ := factorization_eq_of_modEq_prime_pow hp
    (pow_ne_zero _ hR) hmod (by rw [hval]; exact Nat.mul_lt_mul_of_pos_right (by omega) hv)
  exact ⟨hi, hfac.trans hval⟩

/-- The residue construction supplies all the small-prime conditions required by `CRT.lean`. -/
theorem template_small_prime_condition {k R p : ℕ} (h : Fin k → ℕ)
    (hinc : StrictMono h) (hp : p.Prime) (hR : R ≠ 0) (hpR : p ∣ R)
    (hresidue : ∀ i, h i ≡ R ^ (i.val + 1) [MOD R ^ (k + 1)]) :
    ∀ i j, i < j → p ^ (h j - h i).factorization p ∣ h i := by
  intro i j hij
  obtain ⟨hi, hvi⟩ := template_point_order h hp hR hpR hresidue i
  obtain ⟨hj, hvj⟩ := template_point_order h hp hR hpR hresidue j
  have hv : 0 < R.factorization p := (hp.dvd_iff_one_le_factorization hR).mp hpR
  apply prime_power_part_sub_dvd_left hp hi hj (hinc hij)
  rw [hvi, hvj]
  exact (Nat.mul_lt_mul_of_pos_right (by exact Nat.add_lt_add_right hij 1) hv).ne

end Erdos287
