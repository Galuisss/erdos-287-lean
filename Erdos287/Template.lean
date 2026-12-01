import Erdos287.Problem

/-! Integer templates and the consecutive integers attached to an edge. -/

namespace Erdos287

/-- The arithmetic part of a CRT template. -/
structure IntegerTemplate (k : ℕ) where
  point : Fin k → ℕ
  positive : ∀ i, 0 < point i
  increasing : StrictMono point
  difference_dvd : ∀ i j, i < j → point j - point i ∣ point i

namespace IntegerTemplate

variable {k : ℕ} (A : IntegerTemplate k)

/-- Common multiple used to make all the prime-producing slopes integral. -/
def modulus : ℕ := Finset.univ.lcm A.point

theorem point_dvd_modulus (i : Fin k) : A.point i ∣ A.modulus :=
  Finset.dvd_lcm (Finset.mem_univ i)

theorem modulus_pos : 0 < A.modulus := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (fun i _ => (A.positive i).ne')

/-- The affine expression whose primality marks a template point. -/
def primeForm (i : Fin k) (n : ℕ) : ℕ := (A.modulus / A.point i) * n + 1

def edgeDifference (i j : Fin k) : ℕ := A.point j - A.point i

def edgeLeft (i j : Fin k) (n : ℕ) : ℕ :=
  (A.modulus / A.edgeDifference i j) * n + A.point i / A.edgeDifference i j

theorem edgeDifference_pos {i j : Fin k} (hij : i < j) :
    0 < A.edgeDifference i j :=
  Nat.sub_pos_of_lt (A.increasing hij)

theorem edgeDifference_dvd_left {i j : Fin k} (hij : i < j) :
    A.edgeDifference i j ∣ A.point i := A.difference_dvd i j hij

theorem edgeDifference_dvd_right {i j : Fin k} (hij : i < j) :
    A.edgeDifference i j ∣ A.point j := by
  have h := A.edgeDifference_dvd_left hij
  have hlt := A.increasing hij
  have heq : A.point j = A.point i + A.edgeDifference i j := by
    dsimp [edgeDifference]
    omega
  rw [heq]
  exact dvd_add h (dvd_refl _)

theorem edgeDifference_dvd_modulus {i j : Fin k} (hij : i < j) :
    A.edgeDifference i j ∣ A.modulus :=
  (A.edgeDifference_dvd_left hij).trans (A.point_dvd_modulus i)

private theorem quotient_mul_quotient {d a D : ℕ}
    (hd : 0 < d) (hda : d ∣ a) (haD : a ∣ D) :
    a / d * (D / a) = D / d := by
  apply Nat.eq_of_mul_eq_mul_left hd
  calc
    d * (a / d * (D / a)) = (d * (a / d)) * (D / a) := by ring
    _ = D := by rw [Nat.mul_div_cancel' hda, Nat.mul_div_cancel' haD]
    _ = d * (D / d) := (Nat.mul_div_cancel' (hda.trans haD)).symm

theorem edgeLeft_factorization {i j : Fin k} (hij : i < j) (n : ℕ) :
    A.edgeLeft i j n =
      (A.point i / A.edgeDifference i j) * A.primeForm i n := by
  dsimp [edgeLeft, primeForm]
  rw [mul_add, mul_one, ← mul_assoc,
    quotient_mul_quotient (A.edgeDifference_pos hij)
      (A.edgeDifference_dvd_left hij) (A.point_dvd_modulus i)]

theorem edgeRight_factorization {i j : Fin k} (hij : i < j) (n : ℕ) :
    A.edgeLeft i j n + 1 =
      (A.point j / A.edgeDifference i j) * A.primeForm j n := by
  have hleft := Nat.mul_div_cancel' (A.edgeDifference_dvd_left hij)
  have hright := Nat.mul_div_cancel' (A.edgeDifference_dvd_right hij)
  have hpos := A.edgeDifference_pos hij
  have hlt := A.increasing hij
  have hdiff : A.point j = A.point i + A.edgeDifference i j := by
    dsimp [edgeDifference]
    omega
  have hquot : A.point j / A.edgeDifference i j =
      A.point i / A.edgeDifference i j + 1 := by nlinarith
  dsimp [edgeLeft, primeForm]
  rw [mul_add, mul_one, ← mul_assoc,
    quotient_mul_quotient hpos
      (A.edgeDifference_dvd_right hij) (A.point_dvd_modulus j), hquot]
  omega

theorem primeForm_dvd_edgeLeft {i j : Fin k} (hij : i < j) (n : ℕ) :
    A.primeForm i n ∣ A.edgeLeft i j n := by
  rw [A.edgeLeft_factorization hij n]
  exact dvd_mul_left _ _

theorem primeForm_dvd_edgeRight {i j : Fin k} (hij : i < j) (n : ℕ) :
    A.primeForm j n ∣ A.edgeLeft i j n + 1 := by
  rw [A.edgeRight_factorization hij n]
  exact dvd_mul_left _ _

theorem edgeLeft_mul {i j : Fin k} (hij : i < j) (n : ℕ) :
    A.edgeDifference i j * A.edgeLeft i j n = A.modulus * n + A.point i := by
  dsimp [edgeLeft]
  rw [mul_add, ← mul_assoc,
    Nat.mul_div_cancel' (A.edgeDifference_dvd_modulus hij),
    Nat.mul_div_cancel' (A.edgeDifference_dvd_left hij)]

theorem primeForm_mul (i : Fin k) (n : ℕ) :
    A.point i * A.primeForm i n = A.modulus * n + A.point i := by
  dsimp [primeForm]
  rw [mul_add, mul_one, ← mul_assoc, Nat.mul_div_cancel' (A.point_dvd_modulus i)]

end IntegerTemplate

end Erdos287
