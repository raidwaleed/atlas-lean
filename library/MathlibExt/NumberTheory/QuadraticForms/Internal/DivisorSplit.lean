/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.ClearTail
import Mathlib.Tactic.Ring

/-!
# Splitting a signed rule according to divisibility of the target

When a prime divides the target, restricting the fourth coordinate to multiples of
that prime makes the residual zero modulo the prime. We can omit a positive slot
at that prime from the periodic mask. The complementary branch instead discards
the multiples of the prime. No particular criterion for deciding which primes to
split is required for correctness.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Tail

structure Part where
  factor : ℕ
  omitted : List ℕ

def Part.fits (P : Part) (m : ℕ) : Prop := P.factor ∣ m ∧ ∀ p ∈ P.omitted, ¬ p ∣ m

def Part.expand (P : Part) (p : ℕ) : List Part :=
  [⟨P.factor, p :: P.omitted⟩, ⟨P.factor.lcm p, P.omitted⟩]

def parts : List ℕ → List Part
  | [] => [⟨1, []⟩]
  | p :: ps => (parts ps).flatMap (fun P => P.expand p)

/- Read one record for each part from a stream, and return the unused end of the stream. No lookup
by a potentially nonunique divisor is needed. -/
def collect {α : Type} (read : ℕ → α × ℕ) : List Part → ℕ → List (Part × α) × ℕ
  | [], n => ([], n)
  | P :: ps, n =>
    let u := read n
    let next := collect read ps u.2
    ((P, u.1) :: next.1, next.2)

theorem collect_mem {α : Type} {read : ℕ → α × ℕ} {ps : List Part} {P : Part} (hp : P ∈ ps)
    (n : ℕ) : ∃ d, (P, d) ∈ (collect read ps n).1 := by
  induction ps generalizing n with
  | nil => exact (List.not_mem_nil hp).elim
  | cons Q ps ih =>
    rw [collect]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, List.mem_cons_self⟩
    · obtain ⟨d, hd⟩ := ih hp (read n).2
      exact ⟨d, List.mem_cons_of_mem _ hd⟩

theorem parts_cover (ps : List ℕ) (m : ℕ) : ∃ P ∈ parts ps, P.fits m := by
  induction ps with
  | nil => exact ⟨_, List.mem_cons_self, one_dvd _, by simp⟩
  | cons p ps ih =>
    obtain ⟨P, hP, hf, he⟩ := ih
    by_cases hp : p ∣ m
    · refine ⟨⟨P.factor.lcm p, P.omitted⟩, ?_, Nat.lcm_dvd hf hp, he⟩
      exact List.mem_flatMap.mpr ⟨P, hP, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · refine ⟨⟨P.factor, p :: P.omitted⟩, ?_, hf, ?_⟩
      · exact List.mem_flatMap.mpr ⟨P, hP, List.mem_cons_self⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hp
        · exact he _ hq

namespace Part

def remaining (P : Part) (r : List ℤ) : List ℤ :=
  r.filter fun s => !(decide (0 < s ∧ s ∣ (P.factor : ℤ)))

def aux (P : Part) (M : ℕ) : ℕ :=
  Mask.exclude (Mask.interval M) (Mask.union (fun p =>
    if p ∣ M then Mask.repeatFrom (Mask.one 0) p 0 M else 0) P.omitted)

theorem aux_bit {P : Part} {m M : ℕ} (hp : P.fits m) (hM : 0 < M) :
    (P.aux M).testBit (m % M) = true := by
  refine Mask.exclude_iff.mpr ⟨Mask.interval_iff.mpr (Nat.mod_lt _ hM), ?_⟩
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨p, hmem, hb⟩ := Mask.of_union h
  split at hb
  next hd =>
    have hz := Mask.one_iff.mp (Mask.of_repeatFrom hb)
    rw [zero_add] at hz
    have he := dvd_add (Nat.dvd_of_mod_eq_zero hz.symm) (hd.mul_right (m / M))
    rw [Nat.mod_add_div] at he
    exact hp.2 p hmem he
  next => simp at hb

theorem complete {P : Part} {r : List ℤ} {g : ℤ} (hg : (P.factor : ℤ) ∣ g)
    (h : ∀ s ∈ P.remaining r, Pass s g) : ∀ s ∈ r, Pass s g := by
  intro s hs
  by_cases hd : 0 < s ∧ s ∣ (P.factor : ℤ)
  · exact ⟨Or.inl hd.1, 0, by simpa using hd.2.trans hg⟩
  · exact h s (List.mem_filter.mpr ⟨hs, by simp [hd]⟩)

private theorem transfer {P : Part} {S : Stage} {r : List ℤ} (hr : r ∈ S.rules)
    {d v : ℤ} {m : ℕ} (hp : P.fits m) (hv : (P.factor : ℤ) ∣ v)
    (h : (rotate (P.remaining r) d v).testBit (m % period (P.remaining r)) = true)
    (D : ℤ) : Mask.transfers S D (v + d * m) := by
  let S' : Stage := ⟨S.T, S.test, [], [P.remaining r]⟩
  obtain ⟨l, hl, hc, hd, htest⟩ := rotate_sound (S := S') List.mem_cons_self h D
  rcases htest with hl' | ⟨he, r', hr', h'⟩
  · exact (List.not_mem_nil hl').elim
  have he' : r' = P.remaining r := List.mem_singleton.mp hr'
  subst r'
  have hg := dvd_add hv ((Int.natCast_dvd_natCast.mpr hp.1).mul_left d)
  exact ⟨l, hl, hc, hd, Or.inr ⟨he, r, hr, complete hg h'⟩⟩

/- The reduced test is applied only to coordinates divisible by the factor. -/
def check (P : Part) (B : LocalBlock) (A : Extension) (r : List ℤ) (L top : ℕ)
    (ws : List ℤ) : Bool :=
  let r' := P.remaining r
  let M := period r'
  decide (0 < L ∧ 0 < M) &&
    clear B A r' L top (ws.map (fun w => (P.factor : ℤ) * w))
      [⟨recurring L B.primes, P.aux M⟩]

private theorem clear_part {P : Part} {B : LocalBlock} {A : Extension} {r : List ℤ}
    {L m top : ℕ} (hb : B.valid) (ha : A.T = B.keys.stage.T) (hr : r ∈ B.keys.stage.rules)
    (hp : P.fits m) (hm : top ≤ m) {ws : List ℤ} {rs : List Rect}
    (hc : clear B A (P.remaining r) L top (ws.map (fun w => (P.factor : ℤ) * w)) rs = true)
    {R : Rect} (hR : R ∈ rs) (h : R.holds (m % L) (m % period (P.remaining r))) :
    Extension.covered B.keys.stage A m := by
  obtain ⟨u, hu, hw, hl, ht⟩ := find_trial hc hR h
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
  have hdv : (P.factor : ℤ) ∣ disc A * (P.factor * w) ^ 2 :=
    (dvd_pow (dvd_mul_right _ w) (by decide : 2 ≠ 0)).mul_left _
  have haux := transfer hr hp hdv ht A.T.det
  rw [disc_eq, Receiver.det_eq, neg_mul, neg_mul, ← sub_eq_add_neg] at haux
  have hd := (LocalBlock.basic_sound hb.1 ha).1
  exact Or.inr ⟨_, LocalBlock.admissible hb ha hl (neg_of_start hd (hw.trans hm)) haux⟩

theorem check_sound {P : Part} {B : LocalBlock} {A : Extension} {r : List ℤ}
    {L m top : ℕ} {ws : List ℤ} (hb : B.valid) (ha : A.T = B.keys.stage.T)
    (hr : r ∈ B.keys.stage.rules) (hp : P.fits m) (hm : top ≤ m) (hs : Squarefree m)
    (h : P.check B A r L top ws = true) : Extension.covered B.keys.stage A m := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact clear_part hb ha hr hp hm h.2 List.mem_cons_self
    ⟨recurring_bit hs h.1.1 _, aux_bit hp h.1.2⟩

end Part

end NumberTheory.QuadraticForms.Internal.Sieve.Tail
