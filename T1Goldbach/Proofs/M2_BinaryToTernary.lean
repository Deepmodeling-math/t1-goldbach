import Mathlib.Data.Nat.Prime.Basic
import T1Goldbach.Spec

/-!
# T1Goldbach.Proofs.M2_BinaryToTernary — Binary ⇒ Ternary Goldbach Reduction (0 `sorry`)

Given strong (binary) Goldbach for all even `n ≥ 4`, every odd `m ≥ 7` is a sum of three primes:
write `m = (m - 3) + 3`; the even number `m - 3 ≥ 4` splits as `p + q`, and `3` is prime.
-/

namespace T1Goldbach.Proofs

/-- Strong Goldbach implies weak (ternary) Goldbach for all odd `m ≥ 7`. -/
theorem m2_binary_implies_ternary : M2_BinaryImpliesTernaryProp := by
  intro h m hm h7
  have h_even : 2 ∣ m - 3 := by omega
  have h4 : 4 ≤ m - 3 := by omega
  obtain ⟨p, q, hp, hq, hpq⟩ := h (m - 3) h_even h4
  exact ⟨p, q, 3, hp, hq, Nat.prime_three, by omega⟩

end T1Goldbach.Proofs
