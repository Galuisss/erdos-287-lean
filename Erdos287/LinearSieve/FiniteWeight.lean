import Erdos287.LinearSieve.FiniteTwoStage
import Erdos287.Selberg.SquareExpansion
import Erdos287.Selberg.SupportScale

/-! The actual two-stage upper weight and its finite Dirichlet coefficients. -/

open Finset
open scoped Classical

namespace Erdos287.LinearSieve

noncomputable section

open Chen.LinearSieve (rosserTerms rosserTermValue rosserCoefficient)

attribute [local irreducible] sieveDimension M26

/-- The product of the actual finite sifting primes. -/
def largePrimeProduct (P : Finset ℕ) : ℕ := ∏ p ∈ P, p

/-- The actual pointwise upper weight. -/
def twoStageWeight (S : BoundingSieve) (N : ℝ) (P : Finset ℕ) (Z : ℕ) (D : ℝ) (m : ℕ) : ℝ :=
  Selberg.squareWeight S (Selberg.smallPrimeLevel N) m *
    rosserEval P (fun p => if p ∣ m then 1 else 0) Z true D

/-- The real small-prime square coefficients in the Dirichlet ring. -/
def smallSquareCoefficient (S : BoundingSieve) (N : ℝ) : ArithmeticFunction ℝ :=
  ⟨Selberg.expandedCoefficient S (Selberg.smallPrimeLevel N),
    by simp [Selberg.expandedCoefficient, BoundingSieve.lambdaSquared]⟩

/-- The constructed upper Rosser arithmetic coefficients. -/
def largeRosserCoefficient (P : Finset ℕ) (Z : ℕ) (D : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d = 0 then 0 else rosserCoefficient P Z true D d, by simp⟩

/-- The actual two-stage coefficient is a Dirichlet convolution. -/
def twoStageCoefficient (S : BoundingSieve) (N : ℝ) (P : Finset ℕ) (Z : ℕ) (D : ℝ) :
    ArithmeticFunction ℝ := smallSquareCoefficient S N * largeRosserCoefficient P Z D

/-- A finite carrier containing every nonzero two-stage coefficient. -/
def twoStageCarrier (S : BoundingSieve) (P : Finset ℕ) : Finset ℕ :=
  (S.prodPrimes * largePrimeProduct P).divisors

theorem twoStageWeight_nonneg (S : BoundingSieve) (N : ℝ) (P : Finset ℕ) (Z : ℕ) (D : ℝ)
    (m : ℕ) : 0 ≤ twoStageWeight S N P Z D m := by
  apply mul_nonneg (Selberg.squareWeight_nonneg _ _ _)
  have hb := (Chen.LinearSieve.rosserEval_bounds P (fun p => if p ∣ m then 1 else 0)
    (by intro p hp; split_ifs <;> norm_num) Z D).2
  exact (Chen.LinearSieve.sieveProduct_nonneg P (fun p => if p ∣ m then 1 else 0) Z
    (by intro p hp; split_ifs <;> norm_num)).trans hb

theorem largePrimeProduct_pos (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    0 < largePrimeProduct P := prod_pos (fun p hp => (hP p hp).pos)

/-- Pointwise sifted-set majorization by the actual product weight. -/
theorem twoStageWeight_majorant (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℝ) (Z : ℕ) (D : ℝ)
    (hR : 1 ≤ Selberg.smallPrimeLevel N) (m : ℕ) (hm : 0 < m) :
    (if m.Coprime (S.prodPrimes * largePrimeProduct P) then (1 : ℝ) else 0) ≤
      twoStageWeight S N P Z D m := by
  split_ifs with hcop
  · have hsmall := hcop.coprime_dvd_right (dvd_mul_right S.prodPrimes (largePrimeProduct P))
    have hbig := hcop.coprime_dvd_right (dvd_mul_left (largePrimeProduct P) S.prodPrimes)
    have hnodvd (p : ℕ) (hp : p ∈ P) : ¬p ∣ m := by
      intro hpm
      have hpQ : p ∣ largePrimeProduct P := dvd_prod_of_mem (fun p : ℕ => p) hp
      have hh := Nat.dvd_gcd hpm hpQ
      rw [hbig.gcd_eq_one] at hh
      exact (hP p hp).not_dvd_one hh
    have hprod : sieveProduct P (fun p => if p ∣ m then 1 else 0) Z = 1 := by
      apply prod_eq_one
      intro p hp
      by_cases hpP : p ∈ P
      · simp [hpP, hnodvd p hpP]
      · simp [hpP]
    unfold twoStageWeight
    rw [Selberg.squareWeight_coprime S hR hm hsmall, one_mul]
    have hb := (Chen.LinearSieve.rosserEval_bounds P (fun p => if p ∣ m then 1 else 0)
      (by intro p hp; split_ifs <;> norm_num) Z D).2
    calc
      1 = sieveProduct P (fun p => if p ∣ m then 1 else 0) Z := hprod.symm
      _ ≤ _ := hb
  · exact twoStageWeight_nonneg S N P Z D m

/-- Products of all surviving Rosser strings divide the actual sifting product. -/
theorem rosserTerms_prod_dvd (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Z : ℕ) (upper : Bool) (D : ℝ) {ps : List ℕ} (hps : ps ∈ rosserTerms P Z upper D) :
    ps.prod ∣ largePrimeProduct P := by
  have hprime : ∀ p ∈ ps, p.Prime := fun p hp =>
    hP p (Chen.LinearSieve.mem_rosserTerms_factors P Z upper D hps p hp).1
  apply (Chen.LinearSieve.descending_primes_prod_dvd hprime
    (Chen.LinearSieve.mem_rosserTerms_pairwise P Z upper D hps) _).mpr
  intro p hp
  exact dvd_prod_of_mem (fun p : ℕ => p)
    (Chen.LinearSieve.mem_rosserTerms_factors P Z upper D hps p hp).1

theorem rosserCoefficient_support_product (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Z : ℕ) (D : ℝ) {d : ℕ} (hd : rosserCoefficient P Z true D d ≠ 0) :
    d ∣ largePrimeProduct P := by
  rw [Chen.LinearSieve.rosserCoefficient] at hd
  split_ifs at hd with hex
  · obtain ⟨ps, hps, rfl⟩ := hex
    exact rosserTerms_prod_dvd P hP Z true D hps
  · contradiction

theorem largeRosserCoefficient_eq (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Z : ℕ) (D : ℝ) (d : ℕ) :
    largeRosserCoefficient P Z D d = rosserCoefficient P Z true D d := by
  by_cases hd : d = 0
  · subst d
    have hz : rosserCoefficient P Z true D 0 = 0 := by
      by_contra hh
      have hdiv := rosserCoefficient_support_product P hP Z D hh
      exact (Nat.ne_of_gt (largePrimeProduct_pos P hP)) (by simpa using hdiv)
    simp [largeRosserCoefficient, hz]
  · simp [largeRosserCoefficient, hd]

theorem smallSquareCoefficient_support (S : BoundingSieve) (N : ℝ) {d : ℕ}
    (hd : smallSquareCoefficient S N d ≠ 0) : d ∈ S.prodPrimes.divisors := by
  exact Nat.mem_divisors.mpr ⟨(Selberg.expandedCoefficient_support S hd).1, S.prodPrimes_ne_zero⟩

theorem largeRosserCoefficient_support (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Z : ℕ) (D : ℝ) {d : ℕ} (hd : largeRosserCoefficient P Z D d ≠ 0) :
    d ∈ (largePrimeProduct P).divisors := by
  rw [largeRosserCoefficient_eq P hP] at hd
  exact Nat.mem_divisors.mpr ⟨rosserCoefficient_support_product P hP Z D hd,
    (Nat.ne_of_gt (largePrimeProduct_pos P hP))⟩

theorem twoStageCoefficient_support (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℝ) (Z : ℕ) (D : ℝ) {d : ℕ}
    (hd : twoStageCoefficient S N P Z D d ≠ 0) : d ∈ twoStageCarrier S P := by
  rw [twoStageCoefficient, ArithmeticFunction.mul_apply] at hd
  obtain ⟨ab, hab, hcoeff⟩ := exists_ne_zero_of_sum_ne_zero hd
  rcases mul_ne_zero_iff.mp hcoeff with ⟨ha, hb⟩
  have hSa := Nat.dvd_of_mem_divisors (smallSquareCoefficient_support S N ha)
  have hQb := Nat.dvd_of_mem_divisors (largeRosserCoefficient_support P hP Z D hb)
  apply Nat.mem_divisors.mpr
  refine ⟨?_, Nat.mul_ne_zero S.prodPrimes_ne_zero (Nat.ne_of_gt (largePrimeProduct_pos P hP))⟩
  rw [← (Nat.mem_divisorsAntidiagonal.mp hab).1]
  exact Nat.mul_dvd_mul hSa hQb

/-- The actual finite coefficient support lies below the product of the
small square level and the large Rosser level. -/
theorem twoStageCoefficient_support_scale (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℝ) (Z : ℕ) (D : ℝ) (hD : 1 < D) {d : ℕ}
    (hd : twoStageCoefficient S N P Z D d ≠ 0) :
    (d : ℝ) ≤ (Selberg.smallPrimeLevel N : ℝ) ^ 2 * D := by
  rw [twoStageCoefficient, ArithmeticFunction.mul_apply] at hd
  obtain ⟨ab, hab, hcoeff⟩ := exists_ne_zero_of_sum_ne_zero hd
  rcases mul_ne_zero_iff.mp hcoeff with ⟨ha, hb⟩
  have hSa := (Selberg.expandedCoefficient_support S ha).2
  have hQb : (ab.2 : ℝ) < D := by
    rw [largeRosserCoefficient_eq P hP] at hb
    by_contra hh
    exact hb (Chen.LinearSieve.rosserCoefficient_eq_zero_of_level P hP Z true D hD ab.2 (by linarith))
  have hh := mul_le_mul (by exact_mod_cast hSa : (ab.1 : ℝ) ≤ (Selberg.smallPrimeLevel N : ℝ) ^ 2)
    hQb.le (Nat.cast_nonneg _) (sq_nonneg _)
  have heq : (ab.1 : ℝ) * ab.2 = d := by exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hab).1
  rwa [heq] at hh

/-- Expand a Dirichlet convolution on any two explicit finite carriers. -/
theorem convolution_apply_finite (f g : ArithmeticFunction ℝ) (A B : Finset ℕ)
    (hf : ∀ d, f d ≠ 0 → d ∈ A) (hg : ∀ d, g d ≠ 0 → d ∈ B) (n : ℕ) :
    (f * g) n = ∑ a ∈ A, ∑ b ∈ B, if a * b = n then f a * g b else 0 := by
  rw [← sum_product']
  by_cases hn : n = 0
  · subst n
    simp only [ArithmeticFunction.map_zero]
    symm
    apply sum_eq_zero
    intro ab hab
    split_ifs with h
    · rcases Nat.mul_eq_zero.mp h with ha | hb
      · simp [ha]
      · simp [hb]
    · rfl
  · rw [ArithmeticFunction.mul_apply, ← sum_filter]
    symm
    apply sum_subset
    · intro ab hab
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hab).2, hn⟩
    · intro ab hab hnot
      have heq := (Nat.mem_divisorsAntidiagonal.mp hab).1
      by_cases ha : f ab.1 = 0
      · simp [ha]
      by_cases hb : g ab.2 = 0
      · simp [hb]
      exact (hnot (mem_filter.mpr ⟨mem_product.mpr ⟨hf _ ha, hg _ hb⟩, heq⟩)).elim

/-- Weighted finite summation of a convolution, retaining its exact carrier. -/
theorem sum_convolution_finite (f g : ArithmeticFunction ℝ) (A B C : Finset ℕ)
    (hf : ∀ d, f d ≠ 0 → d ∈ A) (hg : ∀ d, g d ≠ 0 → d ∈ B) (h : ℕ → ℝ) :
    (∑ n ∈ C, (f * g) n * h n) =
      ∑ a ∈ A, ∑ b ∈ B, if a * b ∈ C then f a * g b * h (a * b) else 0 := by
  simp_rw [convolution_apply_finite f g A B hf hg, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  simp only [ite_mul, zero_mul]
  simp

/-- The coefficient has the exact finite expansion on its small and
large divisor carriers. -/
theorem twoStageCoefficient_finite_expansion (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℝ) (Z : ℕ) (D : ℝ) (d : ℕ) :
    twoStageCoefficient S N P Z D d =
      ∑ a ∈ S.prodPrimes.divisors, ∑ b ∈ (largePrimeProduct P).divisors,
        if a * b = d then Selberg.expandedCoefficient S (Selberg.smallPrimeLevel N) a *
          rosserCoefficient P Z true D b else 0 := by
  rw [twoStageCoefficient, convolution_apply_finite _ _ _ _
    (fun a => smallSquareCoefficient_support S N)
    (fun b => largeRosserCoefficient_support P hP Z D)]
  simp only [smallSquareCoefficient, ArithmeticFunction.coe_mk, largeRosserCoefficient_eq P hP]

/-- Summing either factor on divisors of a positive integer is equivalent
to a finite divisibility-indicator sum on its own carrier. -/
theorem sum_divisors_eq_carrier_indicator (f : ArithmeticFunction ℝ) (A : Finset ℕ)
    (hf : ∀ d, f d ≠ 0 → d ∈ A) (hA0 : ∀ d ∈ A, d ≠ 0) (m : ℕ) (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, f d) = ∑ d ∈ A, if d ∣ m then f d else 0 := by
  rw [← sum_filter]
  symm
  apply sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hm⟩
  · intro d hd hnot
    by_contra hfd
    exact hnot (mem_filter.mpr ⟨hf d hfd, Nat.dvd_of_mem_divisors hd⟩)

/-- Exact divisor expansion of the pointwise two-stage weight. -/
theorem sum_divisors_twoStageCoefficient (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℝ) (Z : ℕ) (D : ℝ)
    (hcop : S.prodPrimes.Coprime (largePrimeProduct P)) (m : ℕ) (hm : 0 < m) :
    (∑ d ∈ m.divisors, twoStageCoefficient S N P Z D d) = twoStageWeight S N P Z D m := by
  have hs := sum_convolution_finite (smallSquareCoefficient S N) (largeRosserCoefficient P Z D)
    S.prodPrimes.divisors (largePrimeProduct P).divisors m.divisors
    (fun d => smallSquareCoefficient_support S N)
    (fun d => largeRosserCoefficient_support P hP Z D) (fun _ => 1)
  simp only [mul_one] at hs
  have hfactor : (∑ a ∈ S.prodPrimes.divisors,
      ∑ b ∈ (largePrimeProduct P).divisors,
        if a * b ∈ m.divisors then smallSquareCoefficient S N a * largeRosserCoefficient P Z D b else 0) =
      (∑ a ∈ S.prodPrimes.divisors, if a ∣ m then smallSquareCoefficient S N a else 0) *
        (∑ b ∈ (largePrimeProduct P).divisors, if b ∣ m then largeRosserCoefficient P Z D b else 0) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro a ha
    rw [mul_sum]
    apply sum_congr rfl
    intro b hb
    have hcab := (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors hb)
    have hdiv : a * b ∣ m ↔ a ∣ m ∧ b ∣ m :=
      ⟨fun h => ⟨(dvd_mul_right a b).trans h, (dvd_mul_left b a).trans h⟩,
        fun h => hcab.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [Nat.mem_divisors, hm.ne', and_true, hdiv]
    split_ifs <;> simp_all only [hm.ne', and_true, true_and, and_false, false_and, not_false_eq_true,
      not_true_eq_false, zero_mul, mul_zero]
    all_goals omega
  have hsmall := sum_divisors_eq_carrier_indicator (smallSquareCoefficient S N)
    S.prodPrimes.divisors (fun d => smallSquareCoefficient_support S N)
    (fun d hd => Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)) m hm.ne'
  have hbig := sum_divisors_eq_carrier_indicator (largeRosserCoefficient P Z D)
    (largePrimeProduct P).divisors (fun d => largeRosserCoefficient_support P hP Z D)
    (fun d hd => Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)) m hm.ne'
  change (∑ d ∈ m.divisors, (smallSquareCoefficient S N * largeRosserCoefficient P Z D) d) = _
  rw [hs, hfactor, ← hsmall, ← hbig]
  unfold twoStageWeight
  rw [Selberg.squareWeight_eq_divisor_sum]
  have hb : (∑ d ∈ m.divisors, largeRosserCoefficient P Z D d) =
      rosserEval P (fun p => if p ∣ m then 1 else 0) Z true D := by
    calc
      _ = ∑ d ∈ m.divisors, rosserCoefficient P Z true D d := by
        apply sum_congr rfl
        intro d hd
        exact largeRosserCoefficient_eq P hP Z D d
      _ = _ := Chen.LinearSieve.sum_divisors_rosserCoefficient P hP Z true D m hm.ne'
  rw [hb]
  rfl

/-- Multiplicativity of the actual `1/φ` density. -/
theorem primeDensity_multiplicative : primeDensity.IsMultiplicative := by
  refine ⟨by simp, ?_⟩
  intro m n hcop
  simp only [primeDensity_apply, Nat.totient_mul hcop, Nat.cast_mul, mul_inv_rev]
  ring

/-- A surviving string evaluates as its actual multiplicative local density. -/
theorem rosserString_density (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Z : ℕ) (D : ℝ) (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative)
    (hgp : ∀ p ∈ P, g p = primeDensity p) {ps : List ℕ}
    (hps : ps ∈ rosserTerms P Z true D) :
    (-1 : ℝ) ^ ps.length * g ps.prod = rosserTermValue primeDensity ps := by
  have hprime : ∀ p ∈ ps, p.Prime := fun p hp =>
    hP p (Chen.LinearSieve.mem_rosserTerms_factors P Z true D hps p hp).1
  have hnd : ps.Nodup := (Chen.LinearSieve.mem_rosserTerms_pairwise P Z true D hps).imp
    (fun h => ne_of_gt h)
  have hpProd : (∏ p ∈ ps.toFinset, p) = ps.prod := by
    simpa only [id_eq, List.map_id] using List.prod_toFinset id hnd
  have hgProd : g ps.prod = (ps.map (fun p => g p)).prod := by
    rw [← hpProd, hg.map_prod_of_prime ps.toFinset (fun p hp => hprime p (List.mem_toFinset.mp hp)),
      List.prod_toFinset _ hnd]
  have hmap : ps.map (fun p => g p) = ps.map primeDensity := by
    apply List.map_congr_left
    intro p hp
    exact hgp p (Chen.LinearSieve.mem_rosserTerms_factors P Z true D hps p hp).1
  rw [hgProd, hmap]
  rfl

/-- The genuine Rosser arithmetic coefficients have the calibrated
recursive prime-density polynomial as their exact finite main term. -/
theorem largeRosserCoefficient_main (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Z : ℕ) (D : ℝ) (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative)
    (hgp : ∀ p ∈ P, g p = primeDensity p) :
    (∑ b ∈ (largePrimeProduct P).divisors, largeRosserCoefficient P Z D b * g b) =
      rosserEval P primeDensity Z true D := by
  simp_rw [largeRosserCoefficient_eq P hP]
  rw [Chen.LinearSieve.sum_rosserCoefficient P hP]
  have heval : rosserEval P primeDensity Z true D =
      ∑ ps ∈ (rosserTerms P Z true D).toFinset, rosserTermValue primeDensity ps := by
    rw [List.sum_toFinset _ (Chen.LinearSieve.rosserTerms_nodup P Z true D)]
    exact (Chen.LinearSieve.rosserTerms_sum P primeDensity Z true D).symm
  rw [heval]
  apply sum_congr rfl
  intro ps hps
  have hps' := List.mem_toFinset.mp hps
  rw [if_pos (Nat.mem_divisors.mpr ⟨rosserTerms_prod_dvd P hP Z true D hps',
    (Nat.ne_of_gt (largePrimeProduct_pos P hP))⟩)]
  exact rosserString_density P hP Z D g hg hgp hps'

/-- Exact main term of the actual Dirichlet-convolution coefficients.
The small density is specified on its complete finite divisor carrier;
the large density is specified at each of its actual primes. -/
theorem twoStageCoefficient_main (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℝ) (Z : ℕ) (D : ℝ)
    (hcop : S.prodPrimes.Coprime (largePrimeProduct P))
    (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative)
    (hgS : ∀ d ∈ S.prodPrimes.divisors, g d = S.nu d)
    (hgP : ∀ p ∈ P, g p = primeDensity p) :
    (∑ d ∈ twoStageCarrier S P, twoStageCoefficient S N P Z D d * g d) =
      twoStageMain S N P Z D := by
  have hs := sum_convolution_finite (smallSquareCoefficient S N) (largeRosserCoefficient P Z D)
    S.prodPrimes.divisors (largePrimeProduct P).divisors (twoStageCarrier S P)
    (fun d => smallSquareCoefficient_support S N)
    (fun d => largeRosserCoefficient_support P hP Z D) g
  rw [twoStageCoefficient, hs, twoStageMain_eq_product,
    ← largeRosserCoefficient_main P hP Z D g hg hgP, sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  have hab : a * b ∈ twoStageCarrier S P := Nat.mem_divisors.mpr
    ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb),
      Nat.mul_ne_zero S.prodPrimes_ne_zero (Nat.ne_of_gt (largePrimeProduct_pos P hP))⟩
  rw [if_pos hab, hg.map_mul_of_coprime
    ((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors hb)), hgS a ha]
  change Selberg.expandedCoefficient S (Selberg.smallPrimeLevel N) a * _ * _ = _
  ring

/-- Prime-level local-density identities extend to every small squarefree divisor. -/
theorem primeDensity_eq_sieveDensity_on_divisors (S : BoundingSieve)
    (hν : ∀ p ∈ S.prodPrimes.primeFactors, S.nu p = 1 / ((p : ℝ) - 1))
    (d : ℕ) (hd : d ∈ S.prodPrimes.divisors) : primeDensity d = S.nu d := by
  have hdS := Nat.dvd_of_mem_divisors hd
  have hdSF := S.prodPrimes_squarefree.squarefree_of_dvd hdS
  rw [← primeDensity_multiplicative.prod_primeFactors hdSF, ← S.nu_mult.prod_primeFactors hdSF]
  apply prod_congr rfl
  intro p hp
  have hpP : p ∈ S.prodPrimes.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans hdS, S.prodPrimes_ne_zero⟩
  rw [primeDensity_prime (Nat.prime_of_mem_primeFactors hp), hν p hpP]

/-- The exact main term for the actual `1/φ` density requires only its
concrete prime values in the small bounding sieve. -/
theorem twoStageCoefficient_primeDensity_main (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℝ) (Z : ℕ) (D : ℝ)
    (hcop : S.prodPrimes.Coprime (largePrimeProduct P))
    (hν : ∀ p ∈ S.prodPrimes.primeFactors, S.nu p = 1 / ((p : ℝ) - 1)) :
    (∑ d ∈ twoStageCarrier S P, twoStageCoefficient S N P Z D d * primeDensity d) =
      twoStageMain S N P Z D :=
  twoStageCoefficient_main S P hP N Z D hcop primeDensity primeDensity_multiplicative
    (primeDensity_eq_sieveDensity_on_divisors S hν) (fun p hp => rfl)

/-- Complete calibrated density main term of the actual finite upper coefficient. -/
theorem twoStageCoefficient_primeDensity_main_bound_M26 (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hcop : S.prodPrimes.Coprime (largePrimeProduct P))
    (hPu : ∀ p ∈ S.prodPrimes.primeFactors, p ≤ Mertens.smallSieveCutoff N)
    (hν : ∀ p ∈ S.prodPrimes.primeFactors, S.nu p = 1 / ((p : ℝ) - 1))
    (hsupport : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) :
    (∑ d ∈ twoStageCarrier S P,
      twoStageCoefficient S N P ⌈N ^ (1 / 4 : ℝ)⌉₊
        (N ^ (DispersionExponents.sieveLevel - 1 / (10 : ℝ) ^ 7)) d * primeDensity d) ≤
      (Selberg.survivalProduct S * sieveProduct P primeDensity ⌈N ^ (1 / 4 : ℝ)⌉₊) *
        (upperLinearSieveFunction (4 * DispersionExponents.sieveLevel) + 2 / (10 : ℝ) ^ 6) := by
  rw [twoStageCoefficient_primeDensity_main S P hP _ _ _ hcop hν]
  exact twoStageMain_bound_M26 S P hP hodd hN hPu hν hsupport

end

end Erdos287.LinearSieve
