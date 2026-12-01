import Erdos287.ClassicalDI.SharedShort.HB.Assembly.Gamma

namespace Erdos287.ClassicalDI

/-- Erdős 287 above the closed classical DI threshold. -/
theorem tailStatement : TailStatement := SharedShort.HB.tailStatement_M0

theorem erdos_287_large (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (hfirst : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (hM : M0 ≤ s ⟨k - 1, by omega⟩) : 3 ≤ Erdos287.max_gap k s :=
  tailStatement k hk s hs hfirst hsum hM

end Erdos287.ClassicalDI

namespace Erdos287

theorem erdos_287_large : ClassicalDI.TailStatement := ClassicalDI.tailStatement

end Erdos287
