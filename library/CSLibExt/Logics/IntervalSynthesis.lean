/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.HalpernShohamHorn
public import CSLibExt.Logics.Modal.SubintervalLogic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Tactic.Ring

/-!
# Synthesis for interval temporal logic with an equivalence over points

This module defines the interval temporal logic `AĀBB̄∼`, the interval logic with the modalities
meets, met by, begun by and begins and a letter `∼` for an equivalence relation on points, and
the two-player synthesis game of Montanari and Sala on its formulas.

## Main definitions

* `Formula`: formulas over atoms and the letter `∼`, built with negation, disjunction and the
  four diamonds. `Formula.IsEquivFree` and `Formula.IsMetByFree` single out the fragments.
* `IntervalStructure`: a labelling of the intervals `[x, y]`, `x ≤ y`, of a linear order by sets of
  atoms, with an equivalence relation on the points that interprets `∼`.
* `Formula.requests`: the temporal requests of a formula, that is, the diamond formulas of its
  extended closure `Formula.closurePlus`.
* `SynthesisProblem`: a formula with the set of its letters and temporal requests that the
  spoiler controls. The duplicator controls its other letters and temporal requests.
* `IsVisitOrder`: the rule for the order in which a play visits the intervals of `ℕ`.
* `SynthesisProblem.Play`, `SynthesisProblem.Strategy`, `SynthesisProblem.Play.Follows`: plays,
  response strategies of the duplicator, and the plays in which she follows one.
* `SynthesisProblem.Play.IsSuccessful`, `SynthesisProblem.Play.HasSuccessfulPrefix`: success of a
  whole play over `ℕ`, and of its prefix over `{0, …, m - 1}`.
* `SynthesisProblem.AdmitsSynthesis`: the problem admits a finite synthesis, or an `ℕ`-synthesis.

## Main results

* `Formula.mem_requests_iff`: the temporal requests are the formulas `⟨R⟩ψ` with `ψ` in the closure.
* `isVisitOrder_iff`: the orders that obey the rule are the bijections from `ℕ` to the intervals of
  `ℕ` along which the right endpoint never decreases. `exists_isVisitOrder` says that there is one.
* `IsVisitOrder.snd_lt_iff`: in an order that obeys the rule, the first `m * (m + 1) / 2` intervals
  are exactly those over `{0, …, m - 1}`.
* `SynthesisProblem.exists_play`: the duplicator can follow any strategy against any order of
  visits that obeys the rule and any choices of the spoiler.

## Conventions

* Intervals may be single points, and `meets` relates `[x, y]` to every interval that starts at `y`,
  single points included. The four relations are taken from `HalpernShohamHorn.Relation.Holds`,
  with weak comparisons for `meets` and `metBy` and strict ones for `begunBy` and `begins`.
* The rules of a play do not restrict the labels of `∼`. If `∼` is a letter of the formula and its
  labels over `ℕ`, or over `{0, …, m - 1}`, do not come from an equivalence relation on these
  points, then the play is not successful over them.
* The letters of a synthesis problem are those that occur in its formula. If `∼` does not occur,
  then no player labels it.

No decidability or undecidability result is stated here.

## References

* A. Montanari and P. Sala, *Interval-based synthesis*, GandALF 2014, EPTCS 161, pp. 102–115,
  Sections 2 and 3 (not read; unverified).
* J. Y. Halpern and Y. Shoham, *A propositional modal logic of time intervals*, Journal of the ACM
  38(4), 1991, pp. 935–962 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Logic.IntervalSynthesis

universe u v

/-! ### The logic -/

/-- The proposition letters: the atoms, and the special letter `∼`, which is interpreted by an
equivalence relation on points. -/
inductive Letter (Atom : Type v) : Type v where
  /-- An ordinary proposition letter. -/
  | atom (a : Atom)
  /-- The letter `∼`. -/
  | equiv

/-- The four interval relations of the logic `AĀBB̄∼`. Their endpoint conditions are in
`Modality.rel_iff`. -/
inductive Modality where
  /-- `A`: the source interval ends where the target starts. -/
  | meets
  /-- `Ā`: the source interval starts where the target ends. -/
  | metBy
  /-- `B`: the target is a proper prefix of the source interval. -/
  | begunBy
  /-- `B̄`: the source interval is a proper prefix of the target. -/
  | begins
  deriving DecidableEq

/-- The accessibility relation of a modality between intervals of a linear order; `R.Rel I J` says
that `J` is accessible from `I`. The relations are those of `HalpernShohamHorn.Relation.Holds`, with
weak comparisons for `meets` and `metBy`, so that the target can be a single point, and with strict
comparisons for `begunBy` and `begins`. -/
def Modality.Rel {D : Type u} [LinearOrder D] :
    Modality → NonemptyInterval D → NonemptyInterval D → Prop
  | .meets => HalpernShohamHorn.Relation.after.Holds .weak
  | .metBy => HalpernShohamHorn.Relation.afterBar.Holds .weak
  | .begunBy => HalpernShohamHorn.Relation.begins.Holds .strict
  | .begins => HalpernShohamHorn.Relation.beginsBar.Holds .strict

/-- **Endpoint conditions of the four interval relations.** For intervals `I = [x, y]` and
`J = [x', y']` of a linear order, `I` meets `J` iff `y = x'`; `I` is met by `J` iff `y' = x`; `I` is
begun by `J` iff `x = x'` and `y' < y`; and `I` begins `J` iff `x = x'` and `y < y'`. -/
theorem Modality.rel_iff {D : Type u} [LinearOrder D] (I J : NonemptyInterval D) :
    (Modality.meets.Rel I J ↔ I.snd = J.fst) ∧
      (Modality.metBy.Rel I J ↔ J.snd = I.fst) ∧
      (Modality.begunBy.Rel I J ↔ I.fst = J.fst ∧ J.snd < I.snd) ∧
      (Modality.begins.Rel I J ↔ I.fst = J.fst ∧ I.snd < J.snd) :=
  ⟨and_iff_left J.fst_le_snd, and_iff_left J.fst_le_snd, Iff.rfl, Iff.rfl⟩

/-- Formulas of the interval temporal logic `AĀBB̄∼`: letters, negation, disjunction, and a diamond
`⟨R⟩` for each of the relations meets, met by, begun by and begins. -/
inductive Formula (Atom : Type v) : Type v where
  /-- A proposition letter: an atom or `∼`. -/
  | letter (p : Letter Atom)
  /-- Negation. -/
  | neg (φ : Formula Atom)
  /-- Disjunction. -/
  | or (φ ψ : Formula Atom)
  /-- The formula `⟨R⟩φ`. -/
  | diamond (R : Modality) (φ : Formula Atom)

namespace Formula

variable {Atom : Type v}

/-- The box formula `[R]φ`, an abbreviation of `¬⟨R⟩¬φ`. -/
def box (R : Modality) (φ : Formula Atom) : Formula Atom := .neg (.diamond R (.neg φ))

/-- The set of subformulas of a formula, the formula itself included. -/
def subformulas : Formula Atom → Set (Formula Atom)
  | .letter p => {.letter p}
  | .neg φ => insert (.neg φ) φ.subformulas
  | .or φ ψ => insert (.or φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .diamond R φ => insert (.diamond R φ) φ.subformulas

/-- The proposition letters that occur in a formula; `∼` is among them only if it occurs. -/
def letters (φ : Formula Atom) : Set (Letter Atom) := {p | .letter p ∈ φ.subformulas}

/-- A formula is `∼`-free if the letter `∼` does not occur in it. The `∼`-free formulas form the
fragment `AĀBB̄`; those that are also free of `⟨Ā⟩` (`Formula.IsMetByFree`) form the fragment
`ABB̄`. -/
def IsEquivFree (φ : Formula Atom) : Prop := .equiv ∉ φ.letters

/-- A formula is free of `⟨Ā⟩` if none of its subformulas is a diamond of the relation met by. These
formulas form the fragment `ABB̄∼`. -/
def IsMetByFree (φ : Formula Atom) : Prop := ∀ ψ, .diamond .metBy ψ ∉ φ.subformulas

/-- The closure of a formula: its subformulas and their negations. The negation of a subformula `¬ψ`
is the formula `¬¬ψ`, which is not identified with `ψ`. -/
def closure (φ : Formula Atom) : Set (Formula Atom) :=
  φ.subformulas ∪ .neg '' φ.subformulas

/-- The extended closure of a formula `φ`: the closure of `φ` together with all formulas `⟨R⟩ψ` and
`[R]ψ`, where `R` is any of the four relations and `ψ` is in the closure of `φ`. -/
def closurePlus (φ : Formula Atom) : Set (Formula Atom) :=
  φ.closure ∪ {χ | ∃ R, ∃ ψ ∈ φ.closure, χ = .diamond R ψ ∨ χ = .box R ψ}

/-- The temporal requests of a formula: the diamond formulas in its extended closure. All four
relations are used, also when the formula itself lies in a fragment without `⟨Ā⟩`. -/
def requests (φ : Formula Atom) : Set (Formula Atom) :=
  {χ ∈ φ.closurePlus | ∃ R ψ, χ = .diamond R ψ}

/-- The argument of a diamond subformula is a subformula. -/
private theorem mem_subformulas_of_diamond {φ ψ : Formula Atom} {R : Modality}
    (h : .diamond R ψ ∈ φ.subformulas) : ψ ∈ φ.subformulas := by
  have self (χ : Formula Atom) : χ ∈ χ.subformulas := by cases χ <;> simp [subformulas]
  induction φ with
  | letter p => simp [subformulas] at h
  | neg φ ih =>
    simp only [subformulas, Set.mem_insert_iff, reduceCtorEq, false_or] at h ⊢
    exact Or.inr (ih h)
  | or φ χ ih₁ ih₂ =>
    simp only [subformulas, Set.mem_insert_iff, reduceCtorEq, false_or, Set.mem_union] at h ⊢
    exact Or.inr (h.imp ih₁ ih₂)
  | diamond S φ ih =>
    simp only [subformulas, Set.mem_insert_iff, diamond.injEq] at h ⊢
    rcases h with ⟨-, rfl⟩ | h
    · exact Or.inr (self ψ)
    · exact Or.inr (ih h)

/-- **Temporal requests of a formula.** A formula is a temporal request of `φ` iff it is `⟨R⟩ψ` for
one of the four relations `R` and some `ψ` in the closure of `φ`. -/
theorem mem_requests_iff {φ χ : Formula Atom} :
    χ ∈ φ.requests ↔ ∃ R, ∃ ψ ∈ φ.closure, χ = .diamond R ψ := by
  constructor
  · rintro ⟨h | ⟨R, ψ, hψ, h | h⟩, S, θ, rfl⟩
    · rcases h with h | ⟨_, -, h⟩
      · exact ⟨S, θ, Or.inl (mem_subformulas_of_diamond h), rfl⟩
      · cases h
    · exact ⟨R, ψ, hψ, h⟩
    · cases h
  · rintro ⟨R, ψ, hψ, rfl⟩
    exact ⟨Or.inr ⟨R, ψ, hψ, Or.inl rfl⟩, R, ψ, rfl⟩

/-- The formulas whose truth the two players fix at each interval: the letters of `φ`, as formulas,
and the temporal requests of `φ`. -/
def controllable (φ : Formula Atom) : Set (Formula Atom) := .letter '' φ.letters ∪ φ.requests

end Formula

/-- An interval structure over a linear order `D`: each interval `[x, y]` with `x ≤ y` is labelled
with the set of atoms that hold there, and an equivalence relation on the points of `D` interprets
the letter `∼`. -/
structure IntervalStructure (D : Type u) [LinearOrder D] (Atom : Type v) extends
    Cslib.Modal.SubintervalLogic.Model D Atom where
  /-- The equivalence relation on points that interprets `∼`. -/
  equiv : Setoid D

namespace IntervalStructure

variable {D : Type u} [LinearOrder D] {Atom : Type v}

/-- Truth of a formula at an interval `I = [x, y]`. An atom holds iff it is in the label of `I`, and
`∼` holds iff `x` and `y` are equivalent. Negation and disjunction have their usual meaning, and
`⟨R⟩φ` holds iff `φ` holds at some interval `J` with `R.Rel I J`. -/
def Satisfies (S : IntervalStructure D Atom) (I : NonemptyInterval D) : Formula Atom → Prop
  | .letter (.atom a) => S.label I a
  | .letter .equiv => S.equiv I.fst I.snd
  | .neg φ => ¬S.Satisfies I φ
  | .or φ ψ => S.Satisfies I φ ∨ S.Satisfies I ψ
  | .diamond R φ => ∃ J, R.Rel I J ∧ S.Satisfies J φ

/-- **Invariance under agreement on the formula’s letters throughout a fixed linear order.** If two
interval structures over the same linear order give each letter of `φ` the same truth value at every
interval, then they give `φ` the same truth value at every interval. -/
theorem satisfies_congr {S S' : IntervalStructure D Atom} {φ : Formula Atom}
    (h : ∀ p ∈ φ.letters, ∀ I, S.Satisfies I (.letter p) ↔ S'.Satisfies I (.letter p))
    (I : NonemptyInterval D) : S.Satisfies I φ ↔ S'.Satisfies I φ := by
  induction φ generalizing I with
  | letter p => exact h p rfl I
  | neg φ ih => exact not_congr (ih (fun p hp => h p (Or.inr hp)) I)
  | or φ ψ ih₁ ih₂ =>
    exact or_congr (ih₁ (fun p hp => h p (Or.inr (Or.inl hp))) I)
      (ih₂ (fun p hp => h p (Or.inr (Or.inr hp))) I)
  | diamond R φ ih =>
    exact exists_congr fun J => and_congr_right fun _ => ih (fun p hp => h p (Or.inr hp)) J

end IntervalStructure

/-! ### The order of the moves -/

/-- The rule for the order in which a play visits the intervals of `ℕ`. The first interval is
`[0, 0]`, and no interval is visited twice. After an interval that ends at `y`, the next one ends at
`y` or at `y + 1`, and it ends at `y + 1` only if all intervals that end at `y` have been visited.
By `isVisitOrder_iff`, every interval is then visited. -/
structure IsVisitOrder (visit : ℕ → NonemptyInterval ℕ) : Prop where
  /-- The first interval is `[0, 0]`. -/
  zero : visit 0 = .pure 0
  /-- No interval is visited twice. -/
  injective : Function.Injective visit
  /-- The next interval has the same right endpoint `y`, or all intervals that end at `y` have been
  visited and the next one ends at `y + 1`. -/
  step (n : ℕ) : (visit (n + 1)).snd = (visit n).snd ∨
    (visit (n + 1)).snd = (visit n).snd + 1 ∧
      ∀ I : NonemptyInterval ℕ, I.snd = (visit n).snd → ∃ k ≤ n, visit k = I

/-- Only finitely many intervals of `ℕ` end before `m`. -/
private theorem finite_snd_lt (m : ℕ) : {I : NonemptyInterval ℕ | I.snd < m}.Finite := by
  refine Set.Finite.of_finite_image (f := NonemptyInterval.toProd) ?_
    NonemptyInterval.toProd_injective.injOn
  refine ((Set.finite_Iio m).prod (Set.finite_Iio m)).subset ?_
  rintro _ ⟨I, hI, rfl⟩
  exact ⟨lt_of_le_of_lt I.fst_le_snd hI, hI⟩

/-- **Characterisation of the visiting orders.** A sequence of intervals of `ℕ` obeys the rule
`IsVisitOrder` iff it runs through every interval exactly once and its right endpoints never
decrease. -/
theorem isVisitOrder_iff {visit : ℕ → NonemptyInterval ℕ} :
    IsVisitOrder visit ↔ Function.Bijective visit ∧ Monotone fun n => (visit n).snd := by
  constructor
  · intro h
    refine ⟨⟨h.injective, fun I => ?_⟩, monotone_nat_of_le_succ fun n => ?_⟩
    · have hex : ∃ n, I.snd < (visit n).snd := by
        by_contra! hle
        refine Set.infinite_range_of_injective h.injective ((finite_snd_lt (I.snd + 1)).subset ?_)
        rintro _ ⟨n, rfl⟩
        exact Nat.lt_succ_of_le (hle n)
      classical
      obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
        have := Nat.find_spec hex
        rw [h0, h.zero] at this
        exact Nat.not_lt_zero _ this
      have hlt := Nat.find_spec hex
      have hle := Nat.find_min hex (m := n) (by omega)
      rw [hn] at hlt
      rcases h.step n with hs | ⟨hs, hall⟩
      · omega
      · obtain ⟨k, -, hk⟩ := hall I (by omega)
        exact ⟨k, hk⟩
    · rcases h.step n with hs | ⟨hs, -⟩ <;> omega
  · rintro ⟨⟨hinj, hsurj⟩, hmono⟩
    refine ⟨?_, hinj, fun n => ?_⟩
    · obtain ⟨k, hk⟩ := hsurj (.pure 0)
      have h0 : (visit 0).snd ≤ (visit k).snd := hmono (Nat.zero_le k)
      rw [hk] at h0
      have h1 : (visit 0).snd = 0 := Nat.le_zero.1 h0
      have h2 : (visit 0).fst = 0 := Nat.le_zero.1 ((visit 0).fst_le_snd.trans h1.le)
      exact NonemptyInterval.ext (Prod.ext h2 h1)
    · have hle : (visit n).snd ≤ (visit (n + 1)).snd := hmono n.le_succ
      rcases hle.eq_or_lt with heq | hlt
      · exact Or.inl heq.symm
      · refine Or.inr ⟨le_antisymm ?_ hlt, fun I hI => ?_⟩
        · obtain ⟨k, hk⟩ := hsurj (.pure ((visit n).snd + 1))
          have hks : (visit k).snd = (visit n).snd + 1 := by rw [hk]; rfl
          rcases Nat.lt_or_ge n k with hnk | hkn
          · exact hks ▸ hmono hnk
          · have : (visit k).snd ≤ (visit n).snd := hmono hkn
            omega
        · obtain ⟨k, rfl⟩ := hsurj I
          refine ⟨k, ?_, rfl⟩
          by_contra! hnk
          have : (visit (n + 1)).snd ≤ (visit k).snd := hmono hnk
          omega

/-- There are `m * (m + 1) / 2` intervals over `{0, …, m - 1}`. -/
private theorem ncard_snd_lt (m : ℕ) :
    {I : NonemptyInterval ℕ | I.snd < m}.ncard = m * (m + 1) / 2 := by
  classical
  have h : {I : NonemptyInterval ℕ | I.snd < m}.ncard =
      ((Finset.range m).sigma fun y => Finset.range (y + 1)).card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun I _ => ⟨I.snd, I.fst⟩) ?_ ?_ ?_
    · intro I hI
      simpa [Nat.lt_succ_iff] using ⟨hI, I.fst_le_snd⟩
    · intro I J _ _ hIJ
      simp only [Sigma.mk.injEq, heq_eq_eq] at hIJ
      exact NonemptyInterval.ext (Prod.ext hIJ.2 hIJ.1)
    · rintro ⟨y, x⟩ hx
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range] at hx
      exact ⟨⟨(x, y), Nat.lt_succ_iff.1 hx.2⟩, hx.1, rfl⟩
  rw [h, Finset.card_sigma]
  simp only [Finset.card_range]
  rw [Finset.sum_add_distrib, Finset.sum_range_id]
  rcases m with _ | m
  · rfl
  · simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
    have : (m + 1) * (m + 1 + 1) = (m + 1) * m + (m + 1) * 2 := by ring
    rw [this, Nat.add_mul_div_right _ _ (by norm_num)]

/-- **Prefixes of a visiting order that cover an initial segment.** In a sequence that obeys the
rule `IsVisitOrder`, the interval with index `n`, counted from `0`, lies over `{0, …, m - 1}` iff
`n < m * (m + 1) / 2`. -/
theorem IsVisitOrder.snd_lt_iff {visit : ℕ → NonemptyInterval ℕ} (h : IsVisitOrder visit)
    (n m : ℕ) : (visit n).snd < m ↔ n < m * (m + 1) / 2 := by
  obtain ⟨hbij, hmono⟩ := isVisitOrder_iff.1 h
  have himg : visit '' {n | (visit n).snd < m} = {I | I.snd < m} :=
    Set.image_preimage_eq {I : NonemptyInterval ℕ | I.snd < m} hbij.2
  have hfin : {n | (visit n).snd < m}.Finite :=
    Set.Finite.of_finite_image (himg ▸ finite_snd_lt m) hbij.1.injOn
  have hcard : {n | (visit n).snd < m}.ncard = m * (m + 1) / 2 := by
    rw [← ncard_snd_lt, ← himg, Set.ncard_image_of_injective _ hbij.1]
  rw [← hcard]
  constructor
  · intro hn
    have hsub : Set.Iic n ⊆ {n | (visit n).snd < m} := fun k hk =>
      lt_of_le_of_lt (hmono hk) hn
    have := Set.ncard_le_ncard hsub hfin
    rw [← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic] at this
    omega
  · intro hn
    by_contra hge
    have hsub : {n | (visit n).snd < m} ⊆ Set.Iio n := fun k hk => by
      by_contra hnk
      exact hge (lt_of_le_of_lt (hmono (not_lt.1 hnk)) hk)
    have := Set.ncard_le_ncard hsub (Set.finite_Iio n)
    rw [← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio] at this
    omega

/-- **Existence of a visiting order.** Some sequence of intervals of `ℕ` obeys the rule
`IsVisitOrder`. -/
theorem exists_isVisitOrder : ∃ visit, IsVisitOrder visit := by
  let key : NonemptyInterval ℕ → ℕ := fun I => I.snd * (I.snd + 1) / 2 + I.fst
  have tri (y : ℕ) : (y + 1) * (y + 1 + 1) / 2 = y * (y + 1) / 2 + (y + 1) := by
    have : (y + 1) * (y + 1 + 1) = y * (y + 1) + (y + 1) * 2 := by ring
    rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
  have hlt {I J : NonemptyInterval ℕ} (h : I.snd < J.snd) : key I < key J := by
    have hm : (I.snd + 1) * (I.snd + 1 + 1) / 2 ≤ J.snd * (J.snd + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul h (Nat.succ_le_succ h))
    have := I.fst_le_snd
    rw [tri] at hm
    simp only [key]
    omega
  have hinj : Function.Injective key := by
    intro I J h
    rcases lt_trichotomy I.snd J.snd with h' | h' | h'
    · exact absurd h (hlt h').ne
    · refine NonemptyInterval.ext (Prod.ext ?_ h')
      simp only [key, h'] at h
      exact Nat.add_left_cancel h
    · exact absurd h (hlt h').ne'
  have hsurj : Function.Surjective key := by
    intro n
    induction n with
    | zero => exact ⟨.pure 0, rfl⟩
    | succ n ih =>
      obtain ⟨I, rfl⟩ := ih
      rcases I.fst_le_snd.eq_or_lt with h | h
      · refine ⟨⟨(0, I.snd + 1), Nat.zero_le _⟩, ?_⟩
        simp only [key]
        rw [tri, h]
        omega
      · exact ⟨⟨(I.fst + 1, I.snd), h⟩, rfl⟩
  let e := Equiv.ofBijective key ⟨hinj, hsurj⟩
  refine ⟨e.symm, isVisitOrder_iff.2 ⟨e.symm.bijective, fun a b hab => ?_⟩⟩
  by_contra! hba
  have : e (e.symm b) < e (e.symm a) := hlt hba
  rw [e.apply_symm_apply, e.apply_symm_apply] at this
  exact absurd hab (not_le.2 this)

/-! ### The game -/

/-- An input of the synthesis problem: a formula, and the set of its letters and temporal requests
that the spoiler controls. The duplicator controls its other letters and temporal requests. -/
structure SynthesisProblem (Atom : Type v) where
  /-- The formula that the duplicator wants to make true at `[0, 0]`. -/
  formula : Formula Atom
  /-- The letters and temporal requests controlled by the spoiler. -/
  spoiler : Set (Formula Atom)
  /-- The spoiler controls only letters and temporal requests of the formula. -/
  spoiler_subset : spoiler ⊆ formula.controllable

/-- The two forms of the synthesis problem: over finite prefixes of `ℕ`, and over `ℕ`. -/
inductive SynthesisDomain where
  /-- Finite synthesis, over some `{0, …, m - 1}`. -/
  | finite
  /-- Synthesis over the natural numbers. -/
  | nat
  deriving DecidableEq

namespace SynthesisProblem

variable {Atom : Type v}

/-- One round of a play. The spoiler has chosen an interval of `ℕ` and the set of those formulas
under his control that are declared true there, and the duplicator has chosen the set of those
formulas under her control that are declared true there. The formulas under the control of a player
that are not in the chosen set are declared false. -/
structure Move (P : SynthesisProblem Atom) where
  /-- The interval visited in this round. -/
  interval : NonemptyInterval ℕ
  /-- The formulas that the spoiler declares true at the interval. -/
  spoilerTrue : 𝒫 P.spoiler
  /-- The formulas that the duplicator declares true at the interval. -/
  duplicatorTrue : 𝒫 (P.formula.controllable \ P.spoiler)

/-- An infinite play: a sequence of rounds whose intervals are visited in an order that obeys the
rule `IsVisitOrder`. Neither player is bound to declare truth values that fit together, those of `∼`
included. -/
structure Play (P : SynthesisProblem Atom) where
  /-- The rounds of the play. -/
  move : ℕ → P.Move
  /-- The intervals are visited in an order that obeys the rule. -/
  isVisitOrder : IsVisitOrder fun n => (move n).interval

/-- A response strategy of the duplicator: from the list of all earlier rounds, the interval that
the spoiler has chosen and the formulas that he has declared true there, it gives the formulas that
she declares true there. -/
abbrev Strategy (P : SynthesisProblem Atom) :=
  List P.Move → NonemptyInterval ℕ → 𝒫 P.spoiler → 𝒫 (P.formula.controllable \ P.spoiler)

namespace Play

variable {P : SynthesisProblem Atom}

/-- The duplicator follows the strategy `σ` in the play `p`: each of her responses is the one that
`σ` gives for the earlier rounds and the choices of the spoiler in the current round. -/
def Follows (p : P.Play) (σ : P.Strategy) : Prop :=
  ∀ n, (p.move n).duplicatorTrue =
    σ ((List.range n).map p.move) (p.move n).interval (p.move n).spoilerTrue

/-- The formulas that one of the two players declares true at the interval `I` in the play `p`. See
`Play.mem_declared_iff` for the interval of a given round. -/
def declared (p : P.Play) (I : NonemptyInterval ℕ) : Set (Formula Atom) :=
  {χ | ∃ n, (p.move n).interval = I ∧
    (χ ∈ (p.move n).spoilerTrue.1 ∨ χ ∈ (p.move n).duplicatorTrue.1)}

/-- **Formulas declared true at the interval of a round.** They are the formulas that the spoiler
declares true in this round and those that the duplicator declares true in this round. -/
theorem mem_declared_iff (p : P.Play) (n : ℕ) {χ : Formula Atom} :
    χ ∈ p.declared (p.move n).interval ↔
      χ ∈ (p.move n).spoilerTrue.1 ∨ χ ∈ (p.move n).duplicatorTrue.1 := by
  refine ⟨?_, fun h => ⟨n, rfl, h⟩⟩
  rintro ⟨k, hk, h⟩
  exact p.isVisitOrder.injective hk ▸ h

variable {D : Type u} [LinearOrder D]

/-- The play `p` induces the interval structure `S` over a linear order `D` that is embedded in `ℕ`:
at each interval of `D`, the letters of the formula that hold in `S` are those declared true in `p`.
If `∼` is one of these letters, then its labels in `p` agree on `D` with the equivalence relation of
`S`. The letters that do not occur in the formula are not restricted. -/
def Induces (p : P.Play) (e : D ↪o ℕ) (S : IntervalStructure D Atom) : Prop :=
  ∀ I, ∀ q ∈ P.formula.letters,
    S.Satisfies I (.letter q) ↔ .letter q ∈ p.declared (I.map e.toOrderHom)

/-- The play `p` is successful over a linear order `D` that is embedded in `ℕ`, with chosen
evaluation point `o`, if it induces an interval structure over `D` that satisfies the formula at
`[o, o]` and in which, at every interval of `D`, a temporal request of the formula holds iff it is
declared true in `p`. A play that induces no interval structure over `D`, because its labels of `∼`
do not come from an equivalence relation there, is not successful over `D`. -/
def IsSuccessfulOn (p : P.Play) (e : D ↪o ℕ) (o : D) : Prop :=
  ∃ S : IntervalStructure D Atom, p.Induces e S ∧ S.Satisfies (.pure o) P.formula ∧
    ∀ I, ∀ χ ∈ P.formula.requests, S.Satisfies I χ ↔ χ ∈ p.declared (I.map e.toOrderHom)

/-- A play is successful if it is successful over `ℕ`: it induces an interval structure over `ℕ`
that satisfies the formula at `[0, 0]` and in which, at every interval, a temporal request of the
formula holds iff it is declared true in the play. -/
def IsSuccessful (p : P.Play) : Prop := p.IsSuccessfulOn (RelEmbedding.refl (· ≤ ·)) 0

/-- The prefix of a play that covers exactly the intervals over `{0, …, m - 1}`, `m > 0`, is
successful: it induces an interval structure over this finite order that satisfies the formula at
`[0, 0]` and in which, at every interval, a temporal request of the formula holds iff it is declared
true in the play. By `IsVisitOrder.snd_lt_iff`, this prefix consists of the first `m * (m + 1) / 2`
rounds. For `m = 0` the statement is false. -/
def HasSuccessfulPrefix (p : P.Play) (m : ℕ) : Prop :=
  ∃ h : 0 < m, p.IsSuccessfulOn (Fin.valOrderEmb m) ⟨0, h⟩

end Play

/-- **Existence of a play that follows a strategy.** Let `σ` be a response strategy of the
duplicator. For every sequence of intervals that obeys the rule `IsVisitOrder` and every sequence of
sets of formulas under the control of the spoiler, there is a play in which the spoiler makes these
choices and the duplicator follows `σ`. -/
theorem exists_play (P : SynthesisProblem Atom) (σ : P.Strategy)
    {visit : ℕ → NonemptyInterval ℕ} (hvisit : IsVisitOrder visit) (s : ℕ → 𝒫 P.spoiler) :
    ∃ p : P.Play, p.Follows σ ∧
      ∀ n, (p.move n).interval = visit n ∧ (p.move n).spoilerTrue = s n := by
  let next (n : ℕ) (l : List P.Move) : P.Move := ⟨visit n, s n, σ l (visit n) (s n)⟩
  let hist : ℕ → List P.Move := fun n => Nat.rec [] (fun n l => l ++ [next n l]) n
  have hhist (n : ℕ) : hist n = (List.range n).map fun k => next k (hist k) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, ← ih]
      rfl
  refine ⟨⟨fun n => next n (hist n), hvisit⟩, fun n => ?_, fun n => ⟨rfl, rfl⟩⟩
  rw [← hhist n]

/-- **Synthesis problem for interval temporal logic with an equivalence over points.** The input is
a formula `φ` of the interval temporal logic `AĀBB̄∼` and a set of letters and temporal requests of
`φ` controlled by the spoiler; the duplicator controls the other letters and temporal requests of
`φ`. Formulas are built from letters, one of which is `∼`, with negation, disjunction and four
diamonds `⟨R⟩`: from `[x, y]`, the relation `A` leads to the intervals `[y, z]`, its converse `Ā` to
the intervals `[z, x]`, the relation `B` to the intervals `[x, z]` with `z < y`, and its converse
`B̄` to the intervals `[x, z]` with `y < z`. The letter `∼` holds at `[x, y]` iff `x` and `y` are
equivalent. The temporal requests of `φ` are the formulas `⟨R⟩ψ`, for each of the four relations
`R`, where `ψ` is a subformula of `φ` or the negation of one.

In a play, every interval `[x, y]` of `ℕ` with `x ≤ y` is visited once, `[0, 0]` first, and the
intervals that end at `y + 1` come after all those that end at `y`. In each round the spoiler
chooses the interval and declares which of the formulas under his control are true there; then the
duplicator does the same for the formulas under her control. Her response strategies may use all
earlier rounds. A play is successful over `ℕ`, or over `{0, …, m - 1}` with `m > 0`, if there is an
interval structure over this order, with `∼` interpreted by an equivalence relation on its points,
such that at every interval the letters and temporal requests of `φ` that are true are those
declared true, and `φ` is true at `[0, 0]`. In particular, a play in which `∼` is a letter of `φ`
and its labels do not come from an equivalence relation on the points of the order is not successful
over it.

* `P.AdmitsSynthesis .finite`: the input `P` admits a finite synthesis, that is, the duplicator has
  a response strategy such that every infinite play in which she follows it is successful over
  `{0, …, m - 1}` for some `m > 0`, which may depend on the play.
* `P.AdmitsSynthesis .nat`: the input `P` admits an `ℕ`-synthesis, that is, the duplicator has a
  response strategy such that every infinite play in which she follows it is successful over `ℕ`.

Source: A. Montanari and P. Sala, *Interval-based synthesis*, GandALF 2014, EPTCS 161, pp. 102–115,
Sections 2 and 3 (not read; unverified). The rule for the labels of `∼` is a convention chosen here.
-/
def AdmitsSynthesis (P : SynthesisProblem Atom) : SynthesisDomain → Prop
  | .finite => ∃ σ : P.Strategy, ∀ p : P.Play, p.Follows σ → ∃ m, p.HasSuccessfulPrefix m
  | .nat => ∃ σ : P.Strategy, ∀ p : P.Play, p.Follows σ → p.IsSuccessful

end SynthesisProblem

end Cslib.Logic.IntervalSynthesis
