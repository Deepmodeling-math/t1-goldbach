import T1Goldbach.Proofs.IntervalCertificates

namespace T1Goldbach.Proofs

/-- The two bounded intervals cover every even number from 4 through 1000. -/
theorem M3_reduce :
    T1Goldbach.Subproblems.M3_BoundedGoldbach_4_500Prop →
    T1Goldbach.Subproblems.M3_BoundedGoldbach_502_1000Prop →
    T1Goldbach.M3_BoundedGoldbach1000Prop := by
  intro lower upper n heven h4 h1000
  rcases le_or_gt n 500 with h500 | h500
  · exact lower n heven h4 h500
  · have h502 : 502 ≤ n := by
      -- The only integer in the gap is 501, which cannot equal twice a natural.
      rcases heven with ⟨k, hk⟩
      omega
    exact upper n heven h502 h1000

/-- The bounded case includes 1000, so the tail needs only a strict lower bound. -/
theorem M5_reduce :
    T1Goldbach.M3_BoundedGoldbach1000Prop →
    T1Goldbach.Subproblems.M5_GoldbachAbove1000Prop →
    T1Goldbach.MainTheoremStatement := by
  intro bounded tail n heven h4
  rcases le_or_gt n 1000 with h1000 | h1000
  · exact bounded n heven h4 h1000
  · exact tail n heven h1000

/-- The registered finite subproblems discharge the entire bounded premise. -/
theorem goldbach_of_tail :
    T1Goldbach.Subproblems.M5_GoldbachAbove1000Prop →
    T1Goldbach.MainTheoremStatement :=
  M5_reduce (M3_reduce bounded_4_500 bounded_502_1000)

end T1Goldbach.Proofs
