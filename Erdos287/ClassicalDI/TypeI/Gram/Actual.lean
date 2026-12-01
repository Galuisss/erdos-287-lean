import Erdos287.ClassicalDI.TypeI.Gram.Mellin

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open Finset Set MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def actualSignedBlockNorm {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (d aux : ℕ) (ε : ℤ) (M twist : ℝ)
    (R H Cb Ns : Finset ℕ) : ℝ :=
  Real.sqrt (∑ c ∈ Cb, ∑ v ∈ Ns,
    ‖actualFirstSignedRow A e N hN f d c aux v ε M twist R H‖ ^ 2)

theorem actualSignedBlockNorm_le_sourceDensity {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (aux : ℕ) (hsf : Squarefree aux)
    (haux : aux.Coprime (modulus A)) (hauxN : (aux : ℝ) ≤ N ^ (2 * δ))
    [NeZero (firstFixedModulus A e aux)] (f : ArithmeticFunction ℂ) (d : ℕ) (hd : 0 < d)
    (ε : ℤ) (M twist R₀ H₀ C₀ D : ℝ) (hM : 0 ≤ M)
    (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) (hC₀ : 0 < C₀) (hD : 0 < D)
    (R H Cb Ns : Finset ℕ)
    (hR : ∀ r ∈ R, (r : ℝ) / R₀ ∈ Icc (1 : ℝ) 2)
    (hH : ∀ h ∈ H, (h : ℝ) / H₀ ∈ Icc (1 : ℝ) 2)
    (hCb : ∀ c ∈ Cb, C₀ ≤ c ∧ (c : ℝ) ≤ 2 * C₀)
    (hNs : ∀ v ∈ Ns, D ≤ v ∧ (v : ℝ) ≤ 2 * D) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    let F := firstFixedModulus A e aux
    let a := (ε : ℝ) * M * H₀ / ((F : ℝ) * d ^ 2 * R₀ * C₀)
    let u : ℕ+ := ⟨A.primeSlopes (e (.inl 1)) * F,
      Nat.mul_pos (A.primeSlopes_pos _) (NeZero.pos F)⟩
    actualSignedBlockNorm A e N hN1 f d aux ε M twist R H Cb Ns ≤
      (M / ((F : ℝ) * d ^ 2 * R₀ * C₀)) *
        Real.sqrt (N ^ DITail.omega * actualFirstRootMass A e N hN1 aux haux *
          ((F : ℝ) * (min F H.card : ℕ))) *
        sourceDensityNorm f d R₀ H₀ twist a R H F
          (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0)))) D C₀ u := by
  classical
  intro hN1 F a u
  let W := N ^ DITail.omega * actualFirstRootMass A e N hN1 aux haux *
    ((F : ℝ) * (min F H.card : ℕ))
  let K := M / ((F : ℝ) * d ^ 2 * R₀ * C₀)
  have hF0 : (0 : ℝ) < F := by exact_mod_cast NeZero.pos F
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hK : 0 ≤ K := div_nonneg hM (by positivity)
  have hW : 0 ≤ W := by
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Threshold.pos_of_quarter_le hN).le _)
      (sum_nonneg fun _ _ => abs_nonneg _)) (by positivity)
  have hr (r : ℕ) (hr : r ∈ R) : 0 < r := by
    have hh : R₀ ≤ r := by simpa only [one_mul] using (le_div_iff₀ hR₀).mp (hR r hr).1
    exact_mod_cast hR₀.trans_le hh
  have hper (c : ℕ) (hc : c ∈ Cb) (v : ℕ) :
      ‖actualFirstSignedRow A e N hN1 f d c aux v ε M twist R H‖ ^ 2 ≤
        K ^ 2 * W * ∑ α : ZMod F, ∑ β : ZMod F,
          ‖typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ twist a R H F α β c
            (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
            ((u : ℕ) * v)‖ ^ 2 := by
    have hc0 : 0 < c := by exact_mod_cast hC₀.trans_le (hCb c hc).1
    have hh := actualFirstSignedRow_cauchy_M0 A e hN aux hsf haux hauxN f d c v hd hc0
      ε M twist R₀ H₀ C₀ hR₀ hH₀ hC₀ R H hr
    change ‖actualFirstSignedRow A e N hN1 f d c aux v ε M twist R H‖ ^ 2 ≤
      (M / ((F : ℝ) * d ^ 2 * R₀ * c)) ^ 2 *
        (W * ∑ α : ZMod F, ∑ β : ZMod F,
          ‖typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ twist a R H F α β c
            (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
            ((u : ℕ) * v)‖ ^ 2) at hh
    have hk : M / ((F : ℝ) * d ^ 2 * R₀ * c) ≤ K :=
      div_le_div_of_nonneg_left hM (by positivity)
        (mul_le_mul_of_nonneg_left (hCb c hc).1 (by positivity))
    have hk2 := pow_le_pow_left₀ (div_nonneg hM (by positivity)) hk 2
    apply hh.trans
    have hmul := mul_le_mul_of_nonneg_right hk2
      (show 0 ≤ W * ∑ α : ZMod F, ∑ β : ZMod F,
        ‖typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ twist a R H F α β c
          (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
          ((u : ℕ) * v)‖ ^ 2 from mul_nonneg hW (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
    convert hmul using 1 <;> ring
  have hsum := sum_le_sum (s := Cb) (fun c hc => sum_le_sum (s := Ns) (fun v _ => hper c hc v))
  have hblock : actualSignedBlockNorm A e N hN1 f d aux ε M twist R H Cb Ns ≤
      K * Real.sqrt W * fourierBlockNorm f d R₀ H₀ C₀ twist a R H F
        (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0)))) u Cb Ns := by
    have hleft : actualSignedBlockNorm A e N hN1 f d aux ε M twist R H Cb Ns ^ 2 =
        ∑ c ∈ Cb, ∑ v ∈ Ns, ‖actualFirstSignedRow A e N hN1 f d c aux v ε M twist R H‖ ^ 2 :=
      Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    have hright : fourierBlockNorm f d R₀ H₀ C₀ twist a R H F
        (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0)))) u Cb Ns ^ 2 =
        ∑ c ∈ Cb, ∑ v ∈ Ns, ∑ α : ZMod F, ∑ β : ZMod F,
          ‖typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ twist a R H F α β c
            (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
            ((u : ℕ) * v)‖ ^ 2 :=
      Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    apply (sq_le_sq₀ (show 0 ≤ actualSignedBlockNorm A e N hN1 f d aux ε M twist R H Cb Ns from Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg hK (Real.sqrt_nonneg W)) (Real.sqrt_nonneg _))).mp
    dsimp only [fourierBlockNorm] at hright
    rw [hleft, mul_pow, mul_pow, Real.sq_sqrt hW, hright]
    simpa only [mul_sum] using hsum
  exact hblock.trans (mul_le_mul_of_nonneg_left
    (fourierBlockNorm_le_sourceDensity f d R₀ H₀ C₀ twist a hR₀ hC₀ R H hR hH F _ u hD Cb Ns hCb hNs)
    (mul_nonneg hK (Real.sqrt_nonneg _)))

end

end Erdos287.ClassicalDI.TypeI.Gram
