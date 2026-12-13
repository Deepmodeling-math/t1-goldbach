import T1Goldbach.Subproblems
import Mathlib.Tactic.NormNum.Prime

/-!
Two independently checkable intervals use 58 distinct primes for 499 sums.
Each list entry carries its primality proofs. Only the sums and the endpoint
are reduced by the kernel when checking a block.
-/

namespace T1Goldbach.Proofs
namespace Bounded

-- The half-open interval [a, b) indexes the even numbers 2*k.
private def Covers (a b : ℕ) : Prop :=
  ∀ k : ℕ, a ≤ k → k < b → IsGoldbachDecomp (2 * k)

private theorem join {a b c : ℕ} (left : Covers a b) (right : Covers b c) :
    Covers a c := by
  intro k ha hc
  by_cases h : k < b
  · exact left k ha h
  · exact right k (by omega) hc

-- Certify each distinct prime once. Only the values enter the computation.
private abbrev PrimeNat := {p : ℕ // Nat.Prime p}

private def check (stop : ℕ) : List (PrimeNat × PrimeNat) → ℕ → Bool
  | [], k => decide (k = stop)
  | w :: ws, k => decide (w.1.val + w.2.val = 2 * k) && check stop ws (k + 1)

private theorem check_sound (a b : ℕ) (ws : List (PrimeNat × PrimeNat))
    (h : check b ws a = true) : Covers a b := by
  induction ws generalizing a with
  | nil =>
    simp only [check, decide_eq_true_eq] at h
    intro k ha hb
    omega
  | cons w ws ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    intro k ha hb
    by_cases hk : k = a
    · subst k
      exact ⟨w.1.val, w.2.val, w.1.property, w.2.property, h.1⟩
    · exact ih (a + 1) h.2 k (by omega) hb

private def p2 : PrimeNat := ⟨2, by norm_num⟩
private def p3 : PrimeNat := ⟨3, by norm_num⟩
private def p5 : PrimeNat := ⟨5, by norm_num⟩
private def p7 : PrimeNat := ⟨7, by norm_num⟩
private def p13 : PrimeNat := ⟨13, by norm_num⟩
private def p19 : PrimeNat := ⟨19, by norm_num⟩
private def p23 : PrimeNat := ⟨23, by norm_num⟩
private def p29 : PrimeNat := ⟨29, by norm_num⟩
private def p31 : PrimeNat := ⟨31, by norm_num⟩
private def p37 : PrimeNat := ⟨37, by norm_num⟩
private def p47 : PrimeNat := ⟨47, by norm_num⟩
private def p53 : PrimeNat := ⟨53, by norm_num⟩
private def p61 : PrimeNat := ⟨61, by norm_num⟩
private def p83 : PrimeNat := ⟨83, by norm_num⟩
private def p97 : PrimeNat := ⟨97, by norm_num⟩
private def p101 : PrimeNat := ⟨101, by norm_num⟩
private def p113 : PrimeNat := ⟨113, by norm_num⟩
private def p137 : PrimeNat := ⟨137, by norm_num⟩
private def p139 : PrimeNat := ⟨139, by norm_num⟩
private def p149 : PrimeNat := ⟨149, by norm_num⟩
private def p157 : PrimeNat := ⟨157, by norm_num⟩
private def p179 : PrimeNat := ⟨179, by norm_num⟩
private def p199 : PrimeNat := ⟨199, by norm_num⟩
private def p211 : PrimeNat := ⟨211, by norm_num⟩
private def p233 : PrimeNat := ⟨233, by norm_num⟩
private def p239 : PrimeNat := ⟨239, by norm_num⟩
private def p263 : PrimeNat := ⟨263, by norm_num⟩
private def p281 : PrimeNat := ⟨281, by norm_num⟩
private def p283 : PrimeNat := ⟨283, by norm_num⟩
private def p313 : PrimeNat := ⟨313, by norm_num⟩
private def p349 : PrimeNat := ⟨349, by norm_num⟩
private def p389 : PrimeNat := ⟨389, by norm_num⟩
private def p401 : PrimeNat := ⟨401, by norm_num⟩
private def p409 : PrimeNat := ⟨409, by norm_num⟩
private def p421 : PrimeNat := ⟨421, by norm_num⟩
private def p439 : PrimeNat := ⟨439, by norm_num⟩
private def p461 : PrimeNat := ⟨461, by norm_num⟩
private def p509 : PrimeNat := ⟨509, by norm_num⟩
private def p523 : PrimeNat := ⟨523, by norm_num⟩
private def p563 : PrimeNat := ⟨563, by norm_num⟩
private def p569 : PrimeNat := ⟨569, by norm_num⟩
private def p587 : PrimeNat := ⟨587, by norm_num⟩
private def p599 : PrimeNat := ⟨599, by norm_num⟩
private def p607 : PrimeNat := ⟨607, by norm_num⟩
private def p613 : PrimeNat := ⟨613, by norm_num⟩
private def p647 : PrimeNat := ⟨647, by norm_num⟩
private def p653 : PrimeNat := ⟨653, by norm_num⟩
private def p683 : PrimeNat := ⟨683, by norm_num⟩
private def p709 : PrimeNat := ⟨709, by norm_num⟩
private def p769 : PrimeNat := ⟨769, by norm_num⟩
private def p787 : PrimeNat := ⟨787, by norm_num⟩
private def p811 : PrimeNat := ⟨811, by norm_num⟩
private def p823 : PrimeNat := ⟨823, by norm_num⟩
private def p827 : PrimeNat := ⟨827, by norm_num⟩
private def p881 : PrimeNat := ⟨881, by norm_num⟩
private def p883 : PrimeNat := ⟨883, by norm_num⟩
private def p907 : PrimeNat := ⟨907, by norm_num⟩
private def p971 : PrimeNat := ⟨971, by norm_num⟩

-- Each block is named for its first even number. The sums increase by two.
private theorem block4 : Covers 2 27 :=
  check_sound 2 27
    [(p2, p2), (p3, p3), (p3, p5), (p3, p7), (p5, p7),
     (p7, p7), (p3, p13), (p5, p13), (p7, p13), (p3, p19),
     (p5, p19), (p3, p23), (p5, p23), (p7, p23), (p3, p29),
     (p3, p31), (p5, p31), (p7, p31), (p3, p37), (p5, p37),
     (p7, p37), (p23, p23), (p19, p29), (p3, p47), (p5, p47)] rfl

private theorem block54 : Covers 27 52 :=
  check_sound 27 52
    [(p7, p47), (p3, p53), (p5, p53), (p7, p53), (p31, p31),
     (p3, p61), (p5, p61), (p7, p61), (p23, p47), (p19, p53),
     (p13, p61), (p23, p53), (p31, p47), (p19, p61), (p29, p53),
     (p23, p61), (p3, p83), (p5, p83), (p7, p83), (p31, p61),
     (p47, p47), (p13, p83), (p37, p61), (p3, p97), (p5, p97)] rfl

private theorem block104 : Covers 52 77 :=
  check_sound 52 77
    [(p3, p101), (p5, p101), (p7, p101), (p13, p97), (p29, p83),
     (p13, p101), (p3, p113), (p5, p113), (p7, p113), (p61, p61),
     (p23, p101), (p13, p113), (p31, p97), (p29, p101), (p19, p113),
     (p37, p97), (p23, p113), (p37, p101), (p3, p137), (p3, p139),
     (p5, p139), (p7, p139), (p47, p101), (p13, p137), (p3, p149)] rfl

private theorem block154 : Covers 77 102 :=
  check_sound 77 102
    [(p5, p149), (p7, p149), (p19, p139), (p3, p157), (p5, p157),
     (p7, p157), (p29, p137), (p19, p149), (p13, p157), (p23, p149),
     (p37, p137), (p19, p157), (p29, p149), (p23, p157), (p3, p179),
     (p5, p179), (p7, p179), (p31, p157), (p53, p137), (p13, p179),
     (p37, p157), (p47, p149), (p19, p179), (p61, p139), (p3, p199)] rfl

private theorem block204 : Covers 102 127 :=
  check_sound 102 127
    [(p5, p199), (p7, p199), (p29, p179), (p31, p179), (p13, p199),
     (p3, p211), (p5, p211), (p7, p211), (p83, p137), (p23, p199),
     (p13, p211), (p47, p179), (p29, p199), (p19, p211), (p53, p179),
     (p23, p211), (p3, p233), (p5, p233), (p7, p233), (p3, p239),
     (p5, p239), (p7, p239), (p37, p211), (p101, p149), (p13, p239)] rfl

private theorem block254 : Covers 127 152 :=
  check_sound 127 152
    [(p97, p157), (p23, p233), (p19, p239), (p61, p199), (p23, p239),
     (p31, p233), (p3, p263), (p5, p263), (p7, p263), (p61, p211),
     (p137, p137), (p13, p263), (p139, p139), (p47, p233), (p19, p263),
     (p3, p281), (p3, p283), (p5, p283), (p7, p283), (p29, p263),
     (p13, p281), (p13, p283), (p149, p149), (p19, p281), (p19, p283)] rfl

private theorem block304 : Covers 152 177 :=
  check_sound 152 177
    [(p23, p281), (p23, p283), (p97, p211), (p29, p281), (p29, p283),
     (p31, p283), (p3, p313), (p5, p313), (p7, p313), (p83, p239),
     (p61, p263), (p13, p313), (p47, p281), (p47, p283), (p19, p313),
     (p53, p281), (p23, p313), (p139, p199), (p101, p239), (p29, p313),
     (p31, p313), (p83, p263), (p137, p211), (p37, p313), (p3, p349)] rfl

private theorem block354 : Covers 177 202 :=
  check_sound 177 202
    [(p5, p349), (p7, p349), (p179, p179), (p47, p313), (p13, p349),
     (p83, p281), (p53, p313), (p19, p349), (p137, p233), (p23, p349),
     (p61, p313), (p113, p263), (p29, p349), (p31, p349), (p101, p281),
     (p101, p283), (p37, p349), (p149, p239), (p157, p233), (p3, p389),
     (p5, p389), (p7, p389), (p199, p199), (p137, p263), (p13, p389)] rfl

private theorem block404 : Covers 202 227 :=
  check_sound 202 227
    [(p3, p401), (p5, p401), (p7, p401), (p61, p349), (p3, p409),
     (p5, p409), (p7, p409), (p29, p389), (p19, p401), (p13, p409),
     (p3, p421), (p5, p421), (p7, p421), (p29, p401), (p23, p409),
     (p13, p421), (p47, p389), (p29, p409), (p19, p421), (p3, p439),
     (p5, p439), (p7, p439), (p47, p401), (p29, p421), (p13, p439)] rfl

private theorem block454 : Covers 227 251 :=
  check_sound 227 251
    [(p53, p401), (p47, p409), (p19, p439), (p179, p281), (p23, p439),
     (p3, p461), (p5, p461), (p7, p461), (p31, p439), (p83, p389),
     (p13, p461), (p37, p439), (p239, p239), (p19, p461), (p61, p421),
     (p23, p461), (p47, p439), (p139, p349), (p29, p461), (p31, p461),
     (p211, p283), (p233, p263), (p37, p461), (p61, p439)] rfl

private theorem covers2 : Covers 2 251 :=
  join
    (join (join block4 block54) (join block104 (join block154 block204)))
    (join (join block254 block304) (join block354 (join block404 block454)))

private theorem block502 : Covers 251 276 :=
  check_sound 251 276
    [(p101, p401), (p83, p421), (p97, p409), (p47, p461), (p101, p409),
     (p3, p509), (p5, p509), (p7, p509), (p97, p421), (p239, p281),
     (p13, p509), (p211, p313), (p3, p523), (p5, p523), (p7, p523),
     (p23, p509), (p113, p421), (p13, p523), (p29, p509), (p31, p509),
     (p19, p523), (p83, p461), (p23, p523), (p139, p409), (p149, p401)] rfl

private theorem block552 : Covers 276 301 :=
  check_sound 276 301
    [(p29, p523), (p31, p523), (p47, p509), (p97, p461), (p37, p523),
     (p53, p509), (p281, p283), (p3, p563), (p5, p563), (p7, p563),
     (p3, p569), (p5, p569), (p7, p569), (p139, p439), (p179, p401),
     (p13, p569), (p61, p523), (p23, p563), (p19, p569), (p3, p587),
     (p5, p587), (p7, p587), (p157, p439), (p29, p569), (p13, p587)] rfl

private theorem block602 : Covers 301 326 :=
  check_sound 301 326
    [(p3, p599), (p5, p599), (p7, p599), (p199, p409), (p3, p607),
     (p5, p607), (p7, p607), (p3, p613), (p5, p613), (p7, p613),
     (p23, p599), (p37, p587), (p13, p613), (p29, p599), (p23, p607),
     (p19, p613), (p47, p587), (p23, p613), (p31, p607), (p53, p587),
     (p29, p613), (p31, p613), (p47, p599), (p61, p587), (p3, p647)] rfl

private theorem block652 : Covers 326 351 :=
  check_sound 326 351
    [(p5, p647), (p7, p647), (p3, p653), (p5, p653), (p7, p653),
     (p139, p523), (p101, p563), (p13, p653), (p61, p607), (p23, p647),
     (p19, p653), (p61, p613), (p23, p653), (p31, p647), (p157, p523),
     (p29, p653), (p31, p653), (p3, p683), (p5, p683), (p7, p683),
     (p283, p409), (p47, p647), (p13, p683), (p349, p349), (p47, p653)] rfl

private theorem block702 : Covers 351 376 :=
  check_sound 351 376
    [(p19, p683), (p97, p607), (p23, p683), (p61, p647), (p97, p613),
     (p3, p709), (p5, p709), (p7, p709), (p149, p569), (p37, p683),
     (p13, p709), (p137, p587), (p113, p613), (p19, p709), (p47, p683),
     (p23, p709), (p211, p523), (p53, p683), (p29, p709), (p31, p709),
     (p179, p563), (p61, p683), (p37, p709), (p101, p647), (p97, p653)] rfl

private theorem block752 : Covers 376 401 :=
  check_sound 376 401
    [(p139, p613), (p101, p653), (p47, p709), (p349, p409), (p113, p647),
     (p53, p709), (p157, p607), (p83, p683), (p199, p569), (p61, p709),
     (p3, p769), (p5, p769), (p7, p769), (p179, p599), (p97, p683),
     (p13, p769), (p101, p683), (p139, p647), (p19, p769), (p3, p787),
     (p5, p787), (p7, p787), (p113, p683), (p29, p769), (p13, p787)] rfl

private theorem block802 : Covers 401 426 :=
  check_sound 401 426
    [(p149, p653), (p157, p647), (p19, p787), (p239, p569), (p23, p787),
     (p199, p613), (p3, p811), (p5, p811), (p7, p811), (p137, p683),
     (p53, p769), (p13, p811), (p3, p823), (p5, p823), (p3, p827),
     (p5, p827), (p7, p827), (p13, p823), (p239, p599), (p13, p827),
     (p19, p823), (p281, p563), (p19, p827), (p37, p811), (p23, p827)] rfl

private theorem block852 : Covers 426 451 :=
  check_sound 426 451
    [(p29, p823), (p31, p823), (p29, p827), (p31, p827), (p37, p823),
     (p179, p683), (p37, p827), (p97, p769), (p281, p587), (p47, p823),
     (p61, p811), (p47, p827), (p53, p823), (p439, p439), (p53, p827),
     (p113, p769), (p3, p881), (p3, p883), (p5, p883), (p7, p883),
     (p239, p653), (p13, p881), (p13, p883), (p389, p509), (p19, p881)] rfl

private theorem block902 : Covers 451 476 :=
  check_sound 451 476
    [(p19, p883), (p23, p881), (p23, p883), (p97, p811), (p3, p907),
     (p5, p907), (p7, p907), (p233, p683), (p37, p881), (p13, p907),
     (p239, p683), (p97, p827), (p19, p907), (p47, p881), (p23, p907),
     (p409, p523), (p53, p881), (p29, p907), (p31, p907), (p113, p827),
     (p61, p881), (p37, p907), (p263, p683), (p137, p811), (p139, p811)] rfl

private theorem block952 : Covers 476 501 :=
  check_sound 476 501
    [(p389, p563), (p47, p907), (p349, p607), (p389, p569), (p53, p907),
     (p139, p823), (p83, p881), (p83, p883), (p61, p907), (p401, p569),
     (p149, p823), (p3, p971), (p5, p971), (p7, p971), (p97, p883),
     (p101, p881), (p13, p971), (p199, p787), (p389, p599), (p19, p971),
     (p283, p709), (p23, p971), (p113, p883), (p211, p787), (p29, p971)] rfl

private theorem covers251 : Covers 251 501 :=
  join
    (join (join block502 block552) (join block602 (join block652 block702)))
    (join (join block752 block802) (join block852 (join block902 block952)))

end Bounded

theorem bounded_4_500 : Subproblems.M3_BoundedGoldbach_4_500Prop := by
  intro n he hmin hmax
  obtain ⟨k, rfl⟩ := he
  exact Bounded.covers2 k (by omega) (by omega)

theorem bounded_502_1000 : Subproblems.M3_BoundedGoldbach_502_1000Prop := by
  intro n he hmin hmax
  obtain ⟨k, rfl⟩ := he
  exact Bounded.covers251 k (by omega) (by omega)

end T1Goldbach.Proofs
