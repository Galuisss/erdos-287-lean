import Erdos287.CRT

/-! Bounds for the CRT translation, template height, and common modulus. -/

namespace Erdos287

def templateEdges (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter (fun e => e.1 < e.2)

def edgeModulus {k : ℕ} (h : Fin k → ℕ) : ℕ :=
  (templateEdges k).lcm (fun e => h e.2 - h e.1)

theorem templateEdges_card (k : ℕ) : (templateEdges k).card = k.choose 2 := by
  simpa only [templateEdges, Fintype.card_fin] using
    (Fintype.card_product_filter_lt (α := Fin k))

theorem difference_dvd_edgeModulus {k : ℕ} (h : Fin k → ℕ)
    {i j : Fin k} (hij : i < j) : h j - h i ∣ edgeModulus h := by
  unfold edgeModulus
  exact Finset.dvd_lcm (show (i, j) ∈ templateEdges k by simp [templateEdges, hij])

theorem edgeModulus_pos {k : ℕ} (h : Fin k → ℕ) (hinc : StrictMono h) :
    0 < edgeModulus h := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro e he
  exact (Nat.sub_pos_of_lt (hinc (Finset.mem_filter.mp he).2)).ne'

theorem edgeModulus_le_pow {k U : ℕ} (h : Fin k → ℕ) (hinc : StrictMono h)
    (hU : ∀ i j, i < j → h j - h i ≤ U) :
    edgeModulus h ≤ U ^ k.choose 2 := by
  have hprod : 0 < ∏ e ∈ templateEdges k, (h e.2 - h e.1) :=
    Finset.prod_pos fun e he => Nat.sub_pos_of_lt (hinc (Finset.mem_filter.mp he).2)
  calc
    edgeModulus h ≤ ∏ e ∈ templateEdges k, (h e.2 - h e.1) :=
      Nat.le_of_dvd hprod (Finset.lcm_dvd_prod _ _)
    _ ≤ ∏ _e ∈ templateEdges k, U :=
      Finset.prod_le_prod (fun e he => hU _ _ (Finset.mem_filter.mp he).2)
    _ = _ := by simp only [Finset.prod_const, templateEdges_card]

namespace IntegerTemplate

variable {k : ℕ} (A : IntegerTemplate k)

def height : ℕ := Finset.univ.sup A.point

theorem point_le_height (i : Fin k) : A.point i ≤ A.height :=
  Finset.le_sup (Finset.mem_univ i)

theorem height_le {H : ℕ} (hH : ∀ i, A.point i ≤ H) : A.height ≤ H :=
  Finset.sup_le (fun i _ => hH i)

theorem modulus_le_height_pow : A.modulus ≤ A.height ^ k := by
  have hprod : 0 < ∏ i : Fin k, A.point i := Finset.prod_pos (fun i _ => A.positive i)
  calc
    A.modulus ≤ ∏ i : Fin k, A.point i :=
      Nat.le_of_dvd hprod (Finset.lcm_dvd_prod _ _)
    _ ≤ ∏ _i : Fin k, A.height :=
      Finset.prod_le_prod (fun i _ => A.point_le_height i)
    _ = _ := by simp

theorem height_le_twice_pow_of_translation (hk : 2 ≤ k) (h : Fin k → ℕ)
    {t U : ℕ} (hinc : StrictMono h) (hU : 1 ≤ U) (hpoints : ∀ i, h i ≤ U)
    (htranslate : ∀ i, A.point i = t + h i) (ht : t ≤ edgeModulus h) :
    A.height ≤ 2 * U ^ k.choose 2 := by
  have hq : 1 ≤ k.choose 2 := by
    simpa using Nat.choose_le_choose 2 hk
  have hUpow : U ≤ U ^ k.choose 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < U by omega) hq
  have hQ : edgeModulus h ≤ U ^ k.choose 2 :=
    edgeModulus_le_pow h hinc (fun i j _ => (Nat.sub_le _ _).trans (hpoints j))
  apply A.height_le
  intro i
  rw [htranslate i]
  have := hpoints i
  omega

theorem height_le_dyadic_of_translation (hk : 26 ≤ k) (h : Fin k → ℕ)
    {t U : ℕ} (hinc : StrictMono h) (hU : 1 ≤ U) (hpoints : ∀ i, h i ≤ U)
    (htranslate : ∀ i, A.point i = t + h i) (ht : t ≤ edgeModulus h)
    (hUbound : U ≤ 2 ^ (6 * k ^ 6)) : A.height ≤ 2 ^ (3 * k ^ 8 + 1) := by
  have hq : 2 * k.choose 2 ≤ k ^ 2 := by
    rw [Nat.choose_two_right]
    nlinarith [Nat.div_mul_le_self (k * (k - 1)) 2,
      Nat.mul_le_mul_left k (Nat.sub_le k 1)]
  have he : (6 * k ^ 6) * k.choose 2 ≤ 3 * k ^ 8 := by
    calc
      (6 * k ^ 6) * k.choose 2 = (3 * k ^ 6) * (2 * k.choose 2) := by ring
      _ ≤ (3 * k ^ 6) * k ^ 2 := Nat.mul_le_mul_left _ hq
      _ = 3 * k ^ 8 := by ring
  calc
    A.height ≤ 2 * U ^ k.choose 2 :=
      A.height_le_twice_pow_of_translation (by omega) h hinc hU hpoints htranslate ht
    _ ≤ 2 * (2 ^ (6 * k ^ 6)) ^ k.choose 2 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hUbound _)
    _ = 2 ^ ((6 * k ^ 6) * k.choose 2 + 1) := by
      rw [← pow_mul, pow_succ 2 ((6 * k ^ 6) * k.choose 2), Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem modulus_le_dyadic_of_height (hk : 26 ≤ k)
    (hheight : A.height ≤ 2 ^ (3 * k ^ 8 + 1)) : A.modulus ≤ 2 ^ (k ^ 10) := by
  have hk9 : k ≤ k ^ 9 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 1 ≤ 9)
  have he : (3 * k ^ 8 + 1) * k ≤ k ^ 10 := by
    have h := Nat.mul_le_mul_right (k ^ 9) (by omega : 4 ≤ k)
    nlinarith [show k ^ 9 * k = k ^ 10 by ring]
  calc
    A.modulus ≤ A.height ^ k := A.modulus_le_height_pow
    _ ≤ (2 ^ (3 * k ^ 8 + 1)) ^ k := Nat.pow_le_pow_left hheight _
    _ = 2 ^ ((3 * k ^ 8 + 1) * k) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

end IntegerTemplate

end Erdos287
