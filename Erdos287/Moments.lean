import Erdos287.Groups

namespace Erdos287

noncomputable section

/-- Groups containing a positive count. -/
def hitGroups {G : ℕ} (X : Fin G → ℝ) : Finset (Fin G) :=
  Finset.univ.filter (fun g => 0 < X g)

/-- First moment of the total count over all groups. -/
def groupFirstMoment {α : Type*} {G : ℕ} (t : Finset α) (w : α → ℝ)
    (X : α → Fin G → ℝ) : ℝ :=
  ∑ n ∈ t, w n * ∑ g, X n g

/-- Sum of the second moments within individual groups. -/
def groupSecondMoment {α : Type*} {G : ℕ} (t : Finset α) (w : α → ℝ)
    (X : α → Fin G → ℝ) : ℝ :=
  ∑ n ∈ t, w n * ∑ g, X n g ^ 2

/-- Weighted finite Cauchy-Schwarz, with the weight kept outside the square. -/
theorem weighted_sum_sq_le {α : Type*} (t : Finset α) (w Y : α → ℝ)
    (hw : ∀ n ∈ t, 0 ≤ w n) :
    (∑ n ∈ t, w n * Y n) ^ 2 ≤ (∑ n ∈ t, w n) * ∑ n ∈ t, w n * Y n ^ 2 := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul t hw
    (fun n hn => mul_nonneg (hw n hn) (sq_nonneg (Y n)))
  intro n hn
  exact le_of_eq (by ring)

/-- The square of a sum is bounded by its number of positive terms times its second moment. -/
theorem group_sum_sq_le_hits_mul_second {G : ℕ} (X : Fin G → ℝ)
    (hX : ∀ g, 0 ≤ X g) :
    (∑ g, X g) ^ 2 ≤ ((hitGroups X).card : ℝ) * ∑ g, X g ^ 2 := by
  classical
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := X) (f := fun g => if 0 < X g then (1 : ℝ) else 0)
    (g := fun g => X g ^ 2)
    (by intros; positivity) (by intros; positivity) (by
      intro g hg
      split_ifs with hpos
      · simp
      · have hz : X g = 0 := le_antisymm (le_of_not_gt hpos) (hX g)
        simp [hz])
  simpa [hitGroups, Finset.sum_filter] using h

/-- Finite weighted moments force an occupied group count above `q`. -/
theorem exists_many_hit_groups_of_moments {α : Type*} {G : ℕ}
    (t : Finset α) (w : α → ℝ) (X : α → Fin G → ℝ) (q : ℕ)
    (hw : ∀ n ∈ t, 0 ≤ w n) (hX : ∀ n ∈ t, ∀ g, 0 ≤ X n g)
    (hgap : (q : ℝ) * (∑ n ∈ t, w n) * groupSecondMoment t w X <
      groupFirstMoment t w X ^ 2) :
    ∃ n ∈ t, q + 1 ≤ (hitGroups (X n)).card := by
  classical
  by_contra h
  have hcard : ∀ n ∈ t, (hitGroups (X n)).card ≤ q := by
    intro n hn
    have hh : ¬ q + 1 ≤ (hitGroups (X n)).card := fun hq => h ⟨n, hn, hq⟩
    omega
  have hmass : 0 ≤ ∑ n ∈ t, w n := Finset.sum_nonneg hw
  have hpoint : ∀ n ∈ t, (∑ g, X n g) ^ 2 ≤ (q : ℝ) * ∑ g, X n g ^ 2 := by
    intro n hn
    calc
      (∑ g, X n g) ^ 2 ≤ ((hitGroups (X n)).card : ℝ) * ∑ g, X n g ^ 2 :=
        group_sum_sq_le_hits_mul_second (X n) (hX n hn)
      _ ≤ (q : ℝ) * ∑ g, X n g ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard n hn)
          (Finset.sum_nonneg (fun g _ => sq_nonneg (X n g)))
  have hsecond : (∑ n ∈ t, w n * (∑ g, X n g) ^ 2) ≤
      (q : ℝ) * groupSecondMoment t w X := by
    calc
      _ ≤ ∑ n ∈ t, w n * ((q : ℝ) * ∑ g, X n g ^ 2) :=
        Finset.sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (hpoint n hn) (hw n hn))
      _ = _ := by
        unfold groupSecondMoment
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun n hn => by ring)
  have hCS := weighted_sum_sq_le t w (fun n => ∑ g, X n g) hw
  have hle := hCS.trans (mul_le_mul_of_nonneg_left hsecond hmass)
  dsimp [groupFirstMoment] at hgap
  nlinarith

def momentRelativeError : ℝ := 1 / 100000

def kernelRelativeError : ℝ := 1 / 10000000

def pairMomentCoefficient : ℝ := 20000 / 5399 + 3 / 10000 + momentRelativeError

/-- The concrete error budget for the 26-group argument. -/
def groupMomentRatioBound : ℝ :=
  26 * (1 + momentRelativeError) /
      (3100 * (1 - momentRelativeError) * (1 - kernelRelativeError)) +
    pairMomentCoefficient * ((1 + momentRelativeError) * (1 + kernelRelativeError)) /
      ((1 - momentRelativeError) ^ 2 * (1 - kernelRelativeError) ^ 2)

theorem groupMomentRatioBound_lt_37133 : groupMomentRatioBound < 37133 / 10000 := by
  norm_num [groupMomentRatioBound, pairMomentCoefficient, momentRelativeError, kernelRelativeError]

theorem groupMomentRatioBound_lt : groupMomentRatioBound < 26 / 7 :=
  groupMomentRatioBound_lt_37133.trans (by norm_num)

/-- Bounds for mass, first moment, and the off-diagonal contribution control the ratio. -/
theorem normalized_moment_ratio_le (G Z P Q Zup Pmin E : ℝ)
    (hG : 0 ≤ G) (hZ : 0 ≤ Z) (hZup : Z ≤ Zup)
    (hPmin : 0 < Pmin) (hP : Pmin ≤ P) (hE : 0 ≤ E) (hQ : Q ≤ P + E) :
    G * Z * Q / P ^ 2 ≤ G * Zup / Pmin + G * Zup * E / Pmin ^ 2 := by
  have hPpos : 0 < P := hPmin.trans_le hP
  have hZuppos : 0 ≤ Zup := hZ.trans hZup
  calc
    G * Z * Q / P ^ 2 ≤ G * Z * (P + E) / P ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (mul_nonneg hG hZ))
        (sq_nonneg P)
    _ = G * Z / P + G * Z * E / P ^ 2 := by field_simp
    _ ≤ G * Zup / Pmin + G * Zup * E / Pmin ^ 2 := by
      apply add_le_add
      · exact div_le_div₀ (mul_nonneg hG hZuppos)
          (mul_le_mul_of_nonneg_left hZup hG) hPmin hP
      · exact div_le_div₀ (mul_nonneg (mul_nonneg hG hZuppos) hE)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZup hG) hE)
          (sq_pos_of_pos hPmin) (pow_le_pow_left₀ hPmin.le hP 2)

/-- Raw zero-, first-, and second-moment bounds give the source's normalized ratio. -/
theorem groupMomentRatio_le_of_raw_moments (Z P Q Z₀ T : ℝ)
    (hZ₀ : 0 < Z₀) (hT : 3100 ≤ T) (hZ : 0 ≤ Z)
    (hzero : Z ≤ (1 + momentRelativeError) * Z₀)
    (hfirst : (1 - momentRelativeError) * (1 - kernelRelativeError) * T * Z₀ ≤ P)
    (hsecond : Q ≤ P + pairMomentCoefficient * (1 + kernelRelativeError) * T ^ 2 * Z₀ / 26) :
    26 * Z * Q / P ^ 2 ≤ groupMomentRatioBound := by
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hu : 0 < 1 - momentRelativeError := by norm_num [momentRelativeError]
  have heta : 0 < 1 - kernelRelativeError := by norm_num [kernelRelativeError]
  have hlow : 0 < (1 - momentRelativeError) * (1 - kernelRelativeError) * T * Z₀ :=
    mul_pos (mul_pos (mul_pos hu heta) hTpos) hZ₀
  have hE : 0 ≤ pairMomentCoefficient * (1 + kernelRelativeError) * T ^ 2 * Z₀ / 26 := by
    have hc : 0 ≤ pairMomentCoefficient := by norm_num [pairMomentCoefficient, momentRelativeError]
    have he : 0 ≤ 1 + kernelRelativeError := by norm_num [kernelRelativeError]
    positivity
  have hbase := normalized_moment_ratio_le 26 Z P Q ((1 + momentRelativeError) * Z₀)
    ((1 - momentRelativeError) * (1 - kernelRelativeError) * T * Z₀)
    (pairMomentCoefficient * (1 + kernelRelativeError) * T ^ 2 * Z₀ / 26)
    (by norm_num) hZ hzero hlow hfirst hE hsecond
  calc
    26 * Z * Q / P ^ 2 ≤ _ := hbase
    _ = 26 * (1 + momentRelativeError) /
          (T * (1 - momentRelativeError) * (1 - kernelRelativeError)) +
        pairMomentCoefficient * ((1 + momentRelativeError) * (1 + kernelRelativeError)) /
          ((1 - momentRelativeError) ^ 2 * (1 - kernelRelativeError) ^ 2) := by
      field_simp
    _ ≤ groupMomentRatioBound := by
      unfold groupMomentRatioBound
      apply add_le_add _ le_rfl
      apply div_le_div_of_nonneg_left
      · norm_num [momentRelativeError]
      · positivity
      · gcongr

/-- The normalized aggregate moment bound in the source yields eight occupied groups. -/
theorem exists_eight_hit_groups_of_ratio {α : Type*}
    (t : Finset α) (w : α → ℝ) (X : α → Fin 26 → ℝ)
    (hw : ∀ n ∈ t, 0 ≤ w n) (hX : ∀ n ∈ t, ∀ g, 0 ≤ X n g)
    (hfirst : 0 < groupFirstMoment t w X)
    (hratio : 26 * (∑ n ∈ t, w n) * groupSecondMoment t w X /
      groupFirstMoment t w X ^ 2 ≤ groupMomentRatioBound) :
    ∃ n ∈ t, 8 ≤ (hitGroups (X n)).card := by
  apply exists_many_hit_groups_of_moments t w X 7 hw hX
  have h := (div_lt_iff₀ (sq_pos_of_pos hfirst)).mp (hratio.trans_lt groupMomentRatioBound_lt)
  norm_num only [Nat.cast_ofNat]
  nlinarith

/-- The three finite moment estimates with the stated error budgets force eight hits. -/
theorem exists_eight_hit_groups_of_raw_moments {α : Type*}
    (t : Finset α) (w : α → ℝ) (X : α → Fin 26 → ℝ) (Z₀ T : ℝ)
    (hw : ∀ n ∈ t, 0 ≤ w n) (hX : ∀ n ∈ t, ∀ g, 0 ≤ X n g)
    (hZ₀ : 0 < Z₀) (hT : 3100 ≤ T)
    (hzero : (∑ n ∈ t, w n) ≤ (1 + momentRelativeError) * Z₀)
    (hfirst : (1 - momentRelativeError) * (1 - kernelRelativeError) * T * Z₀ ≤
      groupFirstMoment t w X)
    (hsecond : groupSecondMoment t w X ≤ groupFirstMoment t w X +
      pairMomentCoefficient * (1 + kernelRelativeError) * T ^ 2 * Z₀ / 26) :
    ∃ n ∈ t, 8 ≤ (hitGroups (X n)).card := by
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hu : 0 < 1 - momentRelativeError := by norm_num [momentRelativeError]
  have heta : 0 < 1 - kernelRelativeError := by norm_num [kernelRelativeError]
  have hfirstpos : 0 < groupFirstMoment t w X :=
    (mul_pos (mul_pos (mul_pos hu heta) hTpos) hZ₀).trans_le hfirst
  exact exists_eight_hit_groups_of_ratio t w X hw hX hfirstpos
    (groupMomentRatio_le_of_raw_moments _ _ _ Z₀ T hZ₀ hT
      (Finset.sum_nonneg hw) hzero hfirst hsecond)

/-- The moment estimate directly produces a good pair of occupied centers. -/
theorem exists_good_group_pair_of_ratio {α : Type*}
    (t : Finset α) (w : α → ℝ) (X : α → Fin 26 → ℝ)
    (hw : ∀ n ∈ t, 0 ≤ w n) (hX : ∀ n ∈ t, ∀ g, 0 ≤ X n g)
    (hfirst : 0 < groupFirstMoment t w X)
    (hratio : 26 * (∑ n ∈ t, w n) * groupSecondMoment t w X /
      groupFirstMoment t w X ^ 2 ≤ groupMomentRatioBound) :
    ∃ n ∈ t, ∃ i : Fin 26, ∃ j : Fin 26,
      0 < X n i ∧ 0 < X n j ∧ 7 ≤ j.val - i.val ∧ j.val - i.val ≤ 19 := by
  obtain ⟨n, hn, hcard⟩ := exists_eight_hit_groups_of_ratio t w X hw hX hfirst hratio
  obtain ⟨i, hi, j, hj, hlo, hhi⟩ := exists_good_group_pair (hitGroups (X n)) hcard
  exact ⟨n, hn, i, j, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2, hlo, hhi⟩

end

end Erdos287
