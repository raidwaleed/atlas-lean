/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.IntervalSynthesis

/-!
# Tests for the synthesis problem of interval temporal logic

In the examples with a fixed formula, `p` is the only atom. `ℕ` carries its usual order, and
"no synthesis" means neither a finite synthesis nor an `ℕ`-synthesis.

The logic:

* on `ℕ`, `[0, 1]` meets `[1, 1]`, `[1, 2]` is met by `[1, 1]`, `[0, 2]` is begun by `[0, 1]`, and
  `[0, 1]` begins `[0, 2]`;
* no interval of `ℕ` is begun by itself;
* `¬p` is in the closure of `p`;
* `⟨Ā⟩¬p` is a temporal request of `p`;
* `[A]p` is in the extended closure of `p`, but is not a temporal request of `p`;
* `p` is free of `∼` and of `⟨Ā⟩`, while the formula `∼` is not `∼`-free and `⟨Ā⟩p` is not free of
  `⟨Ā⟩`;
* two interval structures over `ℕ` with the same labels agree on `⟨A⟩p`, whatever their equivalence
  relations.

The order of the moves:

* in every order that obeys the rule, the third interval ends at `1` and the fourth at `2`;
* no order that obeys the rule visits `[0, 2]` second.

The game:

* if the spoiler controls nothing, then the problem admits an `ℕ`-synthesis iff the formula holds at
  `[0, 0]` in some interval structure over `ℕ`, and a finite synthesis iff the formula holds at
  `[0, 0]` in some interval structure over some `{0, …, m - 1}` with `m > 0`;
* if the spoiler controls nothing, then `p` admits a finite synthesis and an `ℕ`-synthesis;
* if the spoiler controls nothing, then `¬∼` admits no synthesis;
* if the spoiler controls nothing, then `⟨B̄⟩p` admits an `ℕ`-synthesis;
* if the spoiler controls a formula `χ`, and in every interval structure `χ` holds at each point
  interval `[o, o]` at which the formula of the problem holds, then the problem admits no synthesis;
* if the spoiler controls `p` alone, then `p` admits no synthesis;
* `∼ ∨ ¬∼` holds at every interval of every interval structure;
* if the spoiler controls `∼` alone, then `∼ ∨ ¬∼` admits no synthesis: the spoiler can declare `∼`
  false at `[0, 0]`;
* if the spoiler controls `⟨A⟩p` alone, then `p ∨ ¬p` admits a finite synthesis, but no
  `ℕ`-synthesis: over `ℕ` the spoiler can declare `⟨A⟩p` true at `[0, 1]` and false at `[1, 1]`.
-/

namespace Cslib.Logic.IntervalSynthesis.Tests

open Formula SynthesisProblem

universe u v

/-- Formulas over one atom. -/
private abbrev Fml := Formula Unit

/-- The formula that consists of the atom. -/
private def p : Fml := .letter (.atom ())

/-- The formula `∼`. -/
private def eqv : Fml := .letter .equiv

/-- The interval `[a, b]` of `ℕ`. -/
private def iv (a b : ℕ) (h : a ≤ b) : NonemptyInterval ℕ := ⟨(a, b), h⟩

/-! ### The logic -/

-- `[0, 1]` meets the point interval `[1, 1]`.
example : Modality.meets.Rel (iv 0 1 (by decide)) (iv 1 1 le_rfl) :=
  (Modality.rel_iff _ _).1.2 rfl

-- `[1, 2]` is met by the point interval `[1, 1]`.
example : Modality.metBy.Rel (iv 1 2 (by decide)) (iv 1 1 le_rfl) :=
  (Modality.rel_iff _ _).2.1.2 rfl

-- `[0, 2]` is begun by `[0, 1]`.
example : Modality.begunBy.Rel (iv 0 2 (by decide)) (iv 0 1 (by decide)) :=
  (Modality.rel_iff _ _).2.2.1.2 ⟨rfl, by decide⟩

-- `[0, 1]` begins `[0, 2]`.
example : Modality.begins.Rel (iv 0 1 (by decide)) (iv 0 2 (by decide)) :=
  (Modality.rel_iff _ _).2.2.2.2 ⟨rfl, by decide⟩

-- No interval of `ℕ` is begun by itself.
example (I : NonemptyInterval ℕ) : ¬Modality.begunBy.Rel I I :=
  fun h => lt_irrefl _ ((Modality.rel_iff I I).2.2.1.1 h).2

-- The closure of `p` contains `¬p`.
example : .neg p ∈ p.closure := Or.inr ⟨p, rfl, rfl⟩

-- `⟨Ā⟩¬p` is a temporal request of `p`.
example : .diamond .metBy (.neg p) ∈ p.requests :=
  mem_requests_iff.2 ⟨.metBy, .neg p, Or.inr ⟨p, rfl, rfl⟩, rfl⟩

-- `[A]p` is in the extended closure of `p`, but it is not a temporal request of `p`.
example : .box .meets p ∈ p.closurePlus ∧ .box .meets p ∉ p.requests := by
  refine ⟨Or.inr ⟨.meets, p, Or.inl rfl, Or.inr rfl⟩, fun h => ?_⟩
  obtain ⟨R, ψ, -, h⟩ := mem_requests_iff.1 h
  cases h

-- The two conditions that single out the fragments.
example : p.IsEquivFree ∧ p.IsMetByFree ∧ ¬eqv.IsEquivFree ∧
    ¬(Formula.diamond .metBy p).IsMetByFree := by
  refine ⟨fun h => ?_, fun ψ h => ?_, fun h => h rfl, fun h => h p (Or.inl rfl)⟩ <;> cases h

-- Equal labels give `⟨A⟩p` equal truth values, since `∼` does not occur in `⟨A⟩p`.
example (S S' : IntervalStructure ℕ Unit) (h : S.label = S'.label) (I : NonemptyInterval ℕ) :
    S.Satisfies I (.diamond .meets p) ↔ S'.Satisfies I (.diamond .meets p) := by
  refine IntervalStructure.satisfies_congr (fun q hq J => ?_) I
  rcases hq with hq | hq
  · cases hq
  · cases hq
    exact iff_of_eq (congrFun (congrFun h J) ())

/-! ### The order of the moves -/

-- The intervals with indices `2` and `3`, counted from `0`, end at `1` and at `2`.
example {visit : ℕ → NonemptyInterval ℕ} (h : IsVisitOrder visit) :
    (visit 2).snd = 1 ∧ (visit 3).snd = 2 := by
  have h1 := h.snd_lt_iff 2 1
  have h2 := h.snd_lt_iff 2 2
  have h3 := h.snd_lt_iff 3 2
  have h4 := h.snd_lt_iff 3 3
  norm_num at h1 h2 h3 h4
  omega

-- An order that visits `[0, 2]` directly after the first interval breaks the rule.
example {visit : ℕ → NonemptyInterval ℕ} (h : visit 1 = iv 0 2 (by decide)) :
    ¬IsVisitOrder visit := fun hv => by
  have := (hv.snd_lt_iff 1 2).2 (by norm_num)
  rw [h] at this
  exact absurd this (by decide)

/-! ### A spoiler who controls nothing -/

variable {Atom : Type v} {P : SynthesisProblem Atom}

/-- If the spoiler controls nothing and `S` satisfies the formula at `[o, o]`, then the duplicator
has a strategy such that every play in which she follows it is successful over the order of `S`: she
declares the truth values of `S`. -/
private theorem follows_of_satisfies {D : Type u} [LinearOrder D] (hP : P.spoiler = ∅)
    (e : D ↪o ℕ) (o : D) (S : IntervalStructure D Atom) (hS : S.Satisfies (.pure o) P.formula) :
    ∃ σ : P.Strategy, ∀ q : P.Play, q.Follows σ → q.IsSuccessfulOn e o := by
  refine ⟨fun _ I _ => ⟨{χ | χ ∈ P.formula.controllable ∧
    ∃ J : NonemptyInterval D, J.map e.toOrderHom = I ∧ S.Satisfies J χ},
    fun χ h => ⟨h.1, by simp [hP]⟩⟩, fun q hq => ?_⟩
  have key (I : NonemptyInterval D) (χ : Formula Atom) (hχ : χ ∈ P.formula.controllable) :
      S.Satisfies I χ ↔ χ ∈ q.declared (I.map e.toOrderHom) := by
    obtain ⟨n, hn⟩ := (isVisitOrder_iff.1 q.isVisitOrder).1.2 (I.map e.toOrderHom)
    dsimp only at hn
    rw [← hn, q.mem_declared_iff, hq n]
    constructor
    · exact fun h => Or.inr ⟨hχ, I, hn.symm, h⟩
    · rintro (h | ⟨-, J, hJ, h⟩)
      · exact absurd ((q.move n).spoilerTrue.2 h) (by simp [hP])
      · rw [hn] at hJ
        have : J = I := NonemptyInterval.ext (Prod.ext
          (e.injective (congrArg (fun K => K.fst) hJ)) (e.injective (congrArg (fun K => K.snd) hJ)))
        exact this ▸ h
  exact ⟨S, fun I a ha => key I _ (Or.inl ⟨a, ha, rfl⟩), hS, fun I χ hχ => key I χ (Or.inr hχ)⟩

/-- If the spoiler controls nothing, then an `ℕ`-synthesis exists iff the formula holds at `[0, 0]`
in some interval structure over `ℕ`. -/
private theorem admits_nat_iff (hP : P.spoiler = ∅) :
    P.AdmitsSynthesis .nat ↔
      ∃ S : IntervalStructure ℕ Atom, S.Satisfies (.pure 0) P.formula := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨visit, hv⟩ := exists_isVisitOrder
    obtain ⟨q, hq, -⟩ := P.exists_play σ hv fun _ => ⟨∅, Set.empty_subset _⟩
    obtain ⟨S, -, hS, -⟩ := hσ q hq
    exact ⟨S, hS⟩
  · rintro ⟨S, hS⟩
    exact follows_of_satisfies hP _ 0 S hS

/-- If the spoiler controls nothing, then a finite synthesis exists iff the formula holds at
`[0, 0]` in some interval structure over some `{0, …, m - 1}` with `m > 0`. -/
private theorem admits_finite_iff (hP : P.spoiler = ∅) :
    P.AdmitsSynthesis .finite ↔
      ∃ (m : ℕ) (h : 0 < m) (S : IntervalStructure (Fin m) Atom),
        S.Satisfies (.pure ⟨0, h⟩) P.formula := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨visit, hv⟩ := exists_isVisitOrder
    obtain ⟨q, hq, -⟩ := P.exists_play σ hv fun _ => ⟨∅, Set.empty_subset _⟩
    obtain ⟨m, h, S, -, hS, -⟩ := hσ q hq
    exact ⟨m, h, S, hS⟩
  · rintro ⟨m, h, S, hS⟩
    obtain ⟨σ, hσ⟩ := follows_of_satisfies hP (Fin.valOrderEmb m) ⟨0, h⟩ S hS
    exact ⟨σ, fun q hq => ⟨m, h, hσ q hq⟩⟩

/-- The synthesis problem for `φ` in which the spoiler controls nothing. -/
private def free (φ : Fml) : SynthesisProblem Unit := ⟨φ, ∅, Set.empty_subset _⟩

-- In the finite witness the duplicator declares `p` true at `[0, 0]`; in the `ℕ` witness she
-- declares it true everywhere.
example : (free p).AdmitsSynthesis .finite ∧ (free p).AdmitsSynthesis .nat :=
  ⟨(admits_finite_iff rfl).2 ⟨1, one_pos, ⟨⟨fun _ _ => True⟩, ⊤⟩, trivial⟩,
    (admits_nat_iff rfl).2 ⟨⟨⟨fun _ _ => True⟩, ⊤⟩, trivial⟩⟩

-- `¬∼` is false at every point interval, since an equivalence relation is reflexive.
example : ¬(free (.neg eqv)).AdmitsSynthesis .finite ∧
    ¬(free (.neg eqv)).AdmitsSynthesis .nat := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨m, h, S, hS⟩ := (admits_finite_iff rfl).1 h
    exact hS (S.equiv.refl _)
  · obtain ⟨S, hS⟩ := (admits_nat_iff rfl).1 h
    exact hS (S.equiv.refl _)

-- The interval `[0, 1]` is a witness for `⟨B̄⟩p` at `[0, 0]`.
example : (free (.diamond .begins p)).AdmitsSynthesis .nat :=
  (admits_nat_iff rfl).2 ⟨⟨⟨fun _ _ => True⟩, ⊤⟩, iv 0 1 (by decide),
    (Modality.rel_iff _ _).2.2.2.2 ⟨rfl, one_pos⟩, trivial⟩

/-! ### A spoiler who can declare a necessary condition false -/

/-- If the spoiler controls a formula `χ` that holds at `[o, o]` whenever the formula of the problem
does, in every interval structure, then the problem admits no synthesis: the spoiler declares
everything under his control false. -/
private theorem not_admits (χ : Formula Atom) (hχ : χ ∈ P.spoiler)
    (h : ∀ (D : Type) [LinearOrder D] (S : IntervalStructure D Atom) (o : D),
      S.Satisfies (.pure o) P.formula → S.Satisfies (.pure o) χ) (d : SynthesisDomain) :
    ¬P.AdmitsSynthesis d := by
  have lose (σ : P.Strategy) : ∃ q : P.Play, q.Follows σ ∧
      ∀ (D : Type) [LinearOrder D] (e : D ↪o ℕ) (o : D), e o = 0 → ¬q.IsSuccessfulOn e o := by
    obtain ⟨visit, hv⟩ := exists_isVisitOrder
    obtain ⟨q, hq, hs⟩ := P.exists_play σ hv fun _ => ⟨∅, Set.empty_subset _⟩
    refine ⟨q, hq, fun D _ e o ho => ?_⟩
    rintro ⟨S, hind, hS, hreq⟩
    have hsat := h D S o hS
    have h0 : (NonemptyInterval.pure o).map e.toOrderHom = (q.move 0).interval := by
      rw [NonemptyInterval.map_pure, q.isVisitOrder.zero]
      exact congrArg _ ho
    have hmem : χ ∈ q.declared (q.move 0).interval := by
      rw [← h0]
      rcases P.spoiler_subset hχ with ⟨a, ha, rfl⟩ | hr
      · exact (hind _ a ha).1 hsat
      · exact (hreq _ χ hr).1 hsat
    rcases (q.mem_declared_iff 0).1 hmem with h' | h'
    · rw [(hs 0).2] at h'
      exact h'
    · exact ((q.move 0).duplicatorTrue.2 h').2 hχ
  cases d with
  | finite =>
    rintro ⟨σ, hσ⟩
    obtain ⟨q, hq, hn⟩ := lose σ
    obtain ⟨m, h0, hm⟩ := hσ q hq
    exact hn _ _ _ rfl hm
  | nat =>
    rintro ⟨σ, hσ⟩
    obtain ⟨q, hq, hn⟩ := lose σ
    exact hn _ _ _ rfl (hσ q hq)

/-- The formula `p`, with `p` controlled by the spoiler. -/
private def given : SynthesisProblem Unit where
  formula := p
  spoiler := {p}
  spoiler_subset := Set.singleton_subset_iff.2 (Or.inl ⟨.atom (), rfl, rfl⟩)

-- If the spoiler controls `p`, then `p` admits no synthesis.
example (d : SynthesisDomain) : ¬given.AdmitsSynthesis d :=
  not_admits p rfl (fun _ _ _ _ h => h) d

/-- The formula `∼ ∨ ¬∼`, with `∼` controlled by the spoiler. -/
private def eqvGiven : SynthesisProblem Unit where
  formula := .or eqv (.neg eqv)
  spoiler := {eqv}
  spoiler_subset := Set.singleton_subset_iff.2 (Or.inl ⟨.equiv, Or.inr (Or.inl rfl), rfl⟩)

-- The formula `∼ ∨ ¬∼` holds everywhere.
example {D : Type u} [LinearOrder D] (S : IntervalStructure D Unit) (I : NonemptyInterval D) :
    S.Satisfies I eqvGiven.formula := em _

-- The spoiler can declare `∼` false at `[0, 0]`, and then the labels of `∼` do not come from an
-- equivalence relation.
example (d : SynthesisDomain) : ¬eqvGiven.AdmitsSynthesis d :=
  not_admits eqv rfl (fun _ _ S o _ => S.equiv.refl o) d

/-! ### A spoiler who controls a temporal request -/

/-- The formula `p ∨ ¬p`, with `⟨A⟩p` controlled by the spoiler. -/
private def request : SynthesisProblem Unit where
  formula := .or p (.neg p)
  spoiler := {.diamond .meets p}
  spoiler_subset := Set.singleton_subset_iff.2
    (Or.inr (mem_requests_iff.2 ⟨.meets, p, Or.inl (Or.inr (Or.inl rfl)), rfl⟩))

-- Over `{0}` the duplicator declares `p` true iff the spoiler has declared `⟨A⟩p` true.
example : request.AdmitsSynthesis .finite := by
  let S (s : Set Fml) : IntervalStructure (Fin 1) Unit :=
    ⟨⟨fun _ _ => .diamond .meets p ∈ s⟩, ⊤⟩
  refine ⟨fun _ _ s => ⟨{χ | χ ∈ request.formula.controllable \ request.spoiler ∧
    (S s.1).Satisfies (.pure 0) χ}, fun χ h => h.1⟩, fun q hq => ⟨1, one_pos, ?_⟩⟩
  have hI (I : NonemptyInterval (Fin 1)) : I = .pure 0 :=
    NonemptyInterval.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  have key (I : NonemptyInterval (Fin 1)) (χ : Fml) (hχ : χ ∈ request.formula.controllable) :
      (S (q.move 0).spoilerTrue.1).Satisfies I χ ↔
        χ ∈ q.declared (I.map (Fin.valOrderEmb 1).toOrderHom) := by
    have h0 : I.map (Fin.valOrderEmb 1).toOrderHom = (q.move 0).interval := by
      rw [hI I, NonemptyInterval.map_pure, q.isVisitOrder.zero]
      rfl
    rw [h0, q.mem_declared_iff, hq 0, hI I]
    by_cases hs : χ ∈ request.spoiler
    · obtain rfl : χ = .diamond .meets p := hs
      constructor
      · rintro ⟨J, -, h⟩
        exact Or.inl h
      · rintro (h | h)
        · exact ⟨.pure 0, (Modality.rel_iff _ _).1.2 rfl, h⟩
        · exact absurd rfl h.1.2
    · constructor
      · exact fun h => Or.inr ⟨⟨hχ, hs⟩, h⟩
      · rintro (h | h)
        · exact absurd ((q.move 0).spoilerTrue.2 h) hs
        · exact h.2
  exact ⟨S (q.move 0).spoilerTrue.1, fun I a ha => key I _ (Or.inl ⟨a, ha, rfl⟩), em _,
    fun I χ hχ => key I χ (Or.inr hχ)⟩

-- The truth of `⟨A⟩p` depends only on the right endpoint, so it cannot be true at `[0, 1]` and
-- false at `[1, 1]`.
example : ¬request.AdmitsSynthesis .nat := by
  rintro ⟨σ, hσ⟩
  obtain ⟨visit, hv⟩ := exists_isVisitOrder
  obtain ⟨q, hq, hs⟩ := request.exists_play σ hv fun n =>
    ⟨{χ | χ = .diamond .meets p ∧ visit n = iv 0 1 (by decide)}, fun χ h => h.1⟩
  obtain ⟨S, -, -, hreq⟩ := hσ q hq
  have key (I : NonemptyInterval ℕ) :
      S.Satisfies I (.diamond .meets p) ↔ I = iv 0 1 (by decide) := by
    obtain ⟨n, hn⟩ := (isVisitOrder_iff.1 q.isVisitOrder).1.2 I
    dsimp only at hn
    have hmap : I.map (OrderEmbedding.toOrderHom (RelEmbedding.refl (· ≤ ·))) =
        (q.move n).interval := hn.symm
    rw [hreq I _ (request.spoiler_subset rfl |>.resolve_left (by rintro ⟨a, -, h⟩; cases h)),
      hmap, q.mem_declared_iff, (hs n).2, ← hn, (hs n).1]
    constructor
    · rintro (h | h)
      · exact h.2
      · exact absurd rfl ((q.move n).duplicatorTrue.2 h).2
    · exact fun h => Or.inl ⟨rfl, h⟩
  obtain ⟨J, hJ, h⟩ := (key (iv 0 1 (by decide))).2 rfl
  have h1 := (key (iv 1 1 le_rfl)).1
    ⟨J, (Modality.rel_iff _ _).1.2 ((Modality.rel_iff _ _).1.1 hJ), h⟩
  exact absurd (congrArg (fun K => K.fst) h1) (by decide)

end Cslib.Logic.IntervalSynthesis.Tests
