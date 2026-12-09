import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import T1Goldbach.Spec

/-!
# T1Goldbach.Proofs.M1_Counting — Goldbach Counting Equivalence (0 `sorry`)

`goldbachCount n` counts the prime pairs `(p, n - p)` with `p < n + 1`.
It is positive exactly when `n` has a binary Goldbach decomposition.

* forward: a nonempty filtered range yields a witness `p` with `p` and `n - p` prime,
  and `p + (n - p) = n` because `p ≤ n`;
* backward: a decomposition `p + q = n` is counted by index `p`, since `p ≤ n` gives
  `p ∈ range (n + 1)` and `n - p = q`.
-/

namespace T1Goldbach.Proofs

theorem m1_goldbach_count_pos_iff : M1_GoldbachCountPosIffProp := by
  intro n
  constructor
  · -- `0 < goldbachCount n` ⟹ a Goldbach decomposition exists
    intro hpos
    have hne : ((Finset.range (n + 1)).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).Nonempty :=
      Finset.card_pos.mp hpos
    obtain ⟨p, hp⟩ := hne
    rw [Finset.mem_filter] at hp
    obtain ⟨hprange, hpprime, hnprime⟩ := hp
    rw [Finset.mem_range] at hprange
    refine ⟨p, n - p, hpprime, hnprime, ?_⟩
    exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp hprange)
  · -- a Goldbach decomposition ⟹ `0 < goldbachCount n`
    rintro ⟨p, q, hpprime, hqprime, hsum⟩
    have hle : p ≤ n := hsum ▸ Nat.le_add_right p q
    have hsub : n - p = q := Nat.sub_eq_of_eq_add (hsum.symm.trans (Nat.add_comm p q))
    refine Finset.card_pos.mpr ⟨p, ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_iff.mpr hle, hpprime, hsub.symm ▸ hqprime⟩

end T1Goldbach.Proofs