import T1Goldbach.Spec
import T1Goldbach.Subproblems

/-!
# M1 — Goldbach Counting Equivalence

`0 < goldbachCount n ↔ IsGoldbachDecomp n`, where
`goldbachCount n` counts the primes `p ≤ n` with `n - p` prime.

Both directions are elementary: the filtered `Finset` is nonempty exactly when it
contains a witness `p`, and `p + (n - p) = n` holds precisely for `p ≤ n`.
-/

namespace T1Goldbach.Proofs

open Classical

/-- **M1**: a positive Goldbach count is equivalent to admitting a Goldbach decomposition. -/
theorem m1_goldbach_count_pos_iff : T1Goldbach.M1_GoldbachCountPosIffProp := by
  intro n
  constructor
  · -- Forward: a positive count yields a witness prime pair.
    intro h
    rw [T1Goldbach.goldbachCount] at h
    obtain ⟨p, hp⟩ := Finset.card_pos.mp h
    rw [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hplt, hpp, hnp⟩ := hp
    exact ⟨p, n - p, hpp, hnp, Nat.add_sub_of_le (by omega)⟩
  · -- Reverse: a decomposition provides a member of the filtered range.
    rintro ⟨p, q, hpp, hqp, hpq⟩
    rw [T1Goldbach.goldbachCount, Finset.card_pos]
    refine ⟨p, ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hpp, ?_⟩
    · have hq : 2 ≤ q := hqp.two_le
      omega
    · have hsub : n - p = q := by rw [← hpq, Nat.add_sub_cancel_left]
      rw [hsub]
      exact hqp

/-- Alias matching the roadmap `proof_aliases` entry. -/
theorem m1 : T1Goldbach.M1_GoldbachCountPosIffProp := m1_goldbach_count_pos_iff

/-- Reduction of M1 to the two registered subproblems. -/
theorem M1_reduce
    (h1 : T1Goldbach.Subproblems.M1_CountPosImpliesDecompProp)
    (h2 : T1Goldbach.Subproblems.M1_DecompImpliesCountPosProp) :
    T1Goldbach.M1_GoldbachCountPosIffProp := by
  intro n
  exact ⟨h1 n, h2 n⟩

/-- Alias of `M1_reduce` matching the roadmap `reduction_decls` entry. -/
theorem m1_reduce
    (h1 : T1Goldbach.Subproblems.M1_CountPosImpliesDecompProp)
    (h2 : T1Goldbach.Subproblems.M1_DecompImpliesCountPosProp) :
    T1Goldbach.M1_GoldbachCountPosIffProp :=
  M1_reduce h1 h2

end T1Goldbach.Proofs
