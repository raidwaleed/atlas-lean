/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.MultivaluedDependencies

/-!
# Tableau queries and the chase for functional and join dependencies

* `TableauQuery A V O`: input attributes `A`, variables `V`, a finite output index type `O`;
  rows `Finset (A → V)`, a total summary `O → V`, and the occurrence invariant
  `summary_mem`: every summary variable occurs in some row.
* `answers`: output tuples `valuate ν q.summary : Tuple O D` (all coordinates `some`) for the
  valuations `ν` mapping every row into the input relation `r : Finset (Tuple A D)`.
* `map`, `addRow`: substitution in rows and summary; insertion of a row, summary unchanged.
  Both carry the invariant without extra hypotheses.

The "jd over R" hypothesis is `j.IsOver Finset.univ`: it is needed for termination and the
terminal characterization, not for soundness. The related atom-set chase is
`CSLibExt/Databases/FunctionalDependencyChase.lean`.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Definitions 4.2.1 and 4.2.3, Section 8.4.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Databases.TableauChase

/-! ### Tableau queries -/

/-- **Tableau query.** A tableau query over the input attribute type `A`, with variables in `V`
and a finite output index type `O`, is a pair `(T, t)` without constants: the tableau `T`, a
finite set of free tuples `A → V`, and the summary `t : O → V`, such that every summary
variable occurs in some row of `T`. `O` is unrelated to `A`; it may be empty (a Boolean query)
and `t` may repeat variables. -/
structure TableauQuery (A V O : Type*) [Finite O] where
  /-- The tableau `T`: a finite set of free tuples `A → V`. -/
  rows : Finset (A → V)
  /-- The summary `t`: the variable of each output index. -/
  summary : O → V
  /-- Occurrence: every summary variable occurs in some row at some input attribute. -/
  summary_mem : ∀ o, ∃ u ∈ rows, ∃ a, u a = summary o

namespace TableauQuery

variable {A V O D : Type*} [Finite O]

/-- **Distinguished variables.** A variable `x` is distinguished in `q` when it is the summary
variable of some output index. -/
def IsDistinguished (q : TableauQuery A V O) (x : V) : Prop :=
  ∃ o, q.summary o = x

/-- **Image of a free tuple under a valuation.** For a valuation `ν : V → D` and a free tuple
`u : A → V` over any index type `A`, the tuple defined at every `a` with value `ν (u a)`. It is
used at the input attributes for rows and at the output indices for the summary. -/
def valuate (ν : V → D) (u : A → V) : Tuple A D :=
  fun a => some (ν (u a))

/-- **Answers of a tableau query.** On a relation `r` over `A`, the answers of `q` are the
output tuples `valuate ν q.summary` over `O` for the valuations `ν : V → D` that map every row
of the tableau into `r`. -/
def answers (q : TableauQuery A V O) (r : Finset (Tuple A D)) : Set (Tuple O D) :=
  {s | ∃ ν : V → D, (∀ u ∈ q.rows, valuate ν u ∈ r) ∧ s = valuate ν q.summary}

/-- **A tableau satisfies dependencies.** For a finite input attribute type `A`, the rows of
`q`, read as a relation whose values are its variables, satisfy every `f ∈ F` and every
`j ∈ J`. The summary plays no role. -/
def Satisfies [Fintype A] [DecidableEq A] [DecidableEq V] (F : Finset (FD A))
    (J : Finset (JD A)) (q : TableauQuery A V O) : Prop :=
  (∀ f ∈ F, f.HoldsIn (↑q.rows : Set (A → V))) ∧
    ∀ j ∈ J, j.HoldsIn (q.rows.image (valuate (id : V → V)))

/-- **Identifying two variables.** The substitution sending `y` to `x`, fixing the rest. -/
def subst [DecidableEq V] (y x : V) (z : V) : V :=
  if z = y then x else z

/-- **Applying a substitution to a tableau query.** Apply `θ : V → V` to every entry of every
row (discarding duplicates) and to the summary. A summary occurrence at row `u`, attribute `a`
becomes an occurrence at the mapped row `θ ∘ u`, attribute `a`. -/
def map [Fintype A] [DecidableEq V] (θ : V → V) (q : TableauQuery A V O) :
    TableauQuery A V O where
  rows := q.rows.image (fun u => θ ∘ u)
  summary := θ ∘ q.summary
  summary_mem o := by
    obtain ⟨u, hu, a, ha⟩ := q.summary_mem o
    exact ⟨θ ∘ u, Finset.mem_image_of_mem _ hu, a, by simp [ha]⟩

/-- **Adding a row.** Insert the free tuple `u` into the tableau of `q`, keeping the summary.
Every previous occurrence witness is still a row. -/
def addRow [Fintype A] [DecidableEq V] (u : A → V) (q : TableauQuery A V O) :
    TableauQuery A V O where
  rows := insert u q.rows
  summary := q.summary
  summary_mem o := by
    obtain ⟨w, hw, a, ha⟩ := q.summary_mem o
    exact ⟨w, Finset.mem_insert_of_mem hw, a, ha⟩

/-- **Distinguished variables survive substitution.** If `x` is distinguished in `q`, then
`θ x` is distinguished in `q.map θ`. -/
theorem IsDistinguished.map [Fintype A] [DecidableEq V] {q : TableauQuery A V O} {x : V}
    (θ : V → V) (h : q.IsDistinguished x) : (q.map θ).IsDistinguished (θ x) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, by simp [TableauQuery.map, ha]⟩

end TableauQuery

open TableauQuery

/-! ### Chase rules -/

/-- **One chase step** for finite sets `F` of functional and `J` of join dependencies over a
finite input attribute type `A`, with linearly ordered variables. The output index type `O`
is unchanged by every step.

* fd rule: for `f ∈ F`, `a ∈ f.rhs` and rows `u, v` agreeing on `f.lhs` with `u a ≠ v a`,
  replace the larger of `u a, v a` by the smaller throughout the rows and the summary.
* jd rule: for `j ∈ J` and a free tuple `u` not in the tableau such that every scheme `X` of
  `j` has a row agreeing with `u` on `X`, add `u`, keeping the summary. -/
inductive ChaseStep {A V O : Type*} [Fintype A] [LinearOrder V] [Finite O]
    (F : Finset (FD A)) (J : Finset (JD A)) : TableauQuery A V O → TableauQuery A V O → Prop
  /-- The fd rule: identify the larger of `u a, v a` with the smaller in rows and summary. -/
  | fd {q : TableauQuery A V O} {f : FD A} {a : A} {u v : A → V} :
      f ∈ F → a ∈ f.rhs → u ∈ q.rows → v ∈ q.rows → (∀ b ∈ f.lhs, u b = v b) → u a ≠ v a →
      ChaseStep F J q (q.map (subst (max (u a) (v a)) (min (u a) (v a))))
  /-- The jd rule: add a free tuple covered by the rows on every scheme of `j`. -/
  | jd {q : TableauQuery A V O} {j : JD A} {u : A → V} :
      j ∈ J → u ∉ q.rows → (∀ X ∈ j.schemes, ∃ w ∈ q.rows, ∀ b ∈ X, w b = u b) →
      ChaseStep F J q (q.addRow u)

/-- **Terminal tableau query.** No chase step for `F` and `J` applies to `q`. -/
def IsTerminal {A V O : Type*} [Fintype A] [LinearOrder V] [Finite O] (F : Finset (FD A))
    (J : Finset (JD A)) (q : TableauQuery A V O) : Prop :=
  ∀ q', ¬ ChaseStep F J q q'

variable {A V O D : Type*} [Fintype A] [DecidableEq A] [LinearOrder V] [Finite O]
  {F : Finset (FD A)} {J : Finset (JD A)}

/-! ### Terminal results -/

omit [LinearOrder V] in
/-- **A covered tuple lies in the join of projections.** Let `r` be a relation over the input
schema, `l` a list of schemes whose union is all of `A`, and `ν` a valuation mapping every
free tuple of `rows` into `r`. If every `X ∈ l` has a tuple of `rows` agreeing with `u` on
`X`, then `valuate ν u` lies in `joinProjections l r`. -/
private lemma valuate_mem_joinProjections [DecidableEq D] {r : Finset (Tuple A D)}
    (hr : IsOver Finset.univ r) {l : List (Finset A)} (hSU : schemaUnion l = Finset.univ)
    {ν : V → D} {rows : Finset (A → V)} (hν : ∀ w ∈ rows, valuate ν w ∈ r) {u : A → V}
    (hcov : ∀ X ∈ l, ∃ w ∈ rows, ∀ b ∈ X, w b = u b) :
    valuate ν u ∈ joinProjections l r := by
  rw [mem_joinProjections hr l fun S _ => Finset.subset_univ _]
  refine ⟨fun b => by simp [hSU, valuate], fun X hX => ?_⟩
  obtain ⟨w, hw, hag⟩ := hcov X hX
  refine Finset.mem_image.mpr ⟨_, hν w hw, ?_⟩
  funext b
  by_cases hb : b ∈ X
  · simp [Tuple.restrict_apply, hb, valuate, hag b hb]
  · simp [Tuple.restrict_apply, hb]

/-- **Terminal means satisfied.** If every join dependency of `J` is over the input schema
(`j.IsOver Finset.univ`), a tableau query is terminal for `F` and `J` exactly when its rows
satisfy `F` and `J`. -/
theorem isTerminal_iff_satisfies (hJ : ∀ j ∈ J, j.IsOver Finset.univ)
    (q : TableauQuery A V O) : IsTerminal F J q ↔ q.Satisfies F J := by
  have hIm : IsOver (Finset.univ : Finset A) (q.rows.image (valuate (id : V → V))) := by
    intro t ht b
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ht
    simp [valuate]
  constructor
  · intro hterm
    refine ⟨fun f hf => ?_, fun j hj => ?_⟩
    · rw [FD.holdsIn_iff_not_exists_violation]
      rintro ⟨t, ht, u, hu, a, ha, hagree, hne⟩
      exact hterm _ (.fd hf ha ht hu hagree hne)
    · ext t
      rw [mem_joinProjections hIm j.schemes fun S _ => Finset.subset_univ _,
        show schemaUnion j.schemes = Finset.univ from hJ j hj]
      constructor
      · rintro ⟨ht, hproj⟩
        choose u hu using fun b => Option.isSome_iff_exists.mp ((ht b).2 (Finset.mem_univ b))
        obtain rfl : t = valuate id u := funext hu
        apply Finset.mem_image_of_mem
        by_contra hmem
        refine hterm _ (.jd hj hmem fun X hX => ?_)
        obtain ⟨_, hs, hseq⟩ := Finset.mem_image.mp (hproj X hX)
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
        exact ⟨w, hw, fun b hb => by
          simpa [Tuple.restrict_apply, hb, valuate] using congrFun hseq b⟩
      · exact fun ht => ⟨hIm t ht, fun _ _ => Finset.mem_image_of_mem _ ht⟩
  · rintro ⟨hF', hJ'⟩ q' hstep
    cases hstep with
    | fd hf ha hu hv hag hne => exact hne (hF' _ hf _ hu _ hv hag _ ha)
    | @jd j u hj hu hcov =>
      have hmem := valuate_mem_joinProjections hIm (hJ j hj)
        (fun w hw => Finset.mem_image_of_mem _ hw) hcov
      obtain ⟨w, hw, hwu⟩ := Finset.mem_image.mp ((hJ' j hj).le hmem)
      have : w = u := (Option.some_injective V).comp_left hwu
      exact hu (this ▸ hw)

/-! ### Termination -/

private def vars (q : TableauQuery A V O) : Finset V :=
  q.rows.biUnion (fun u => Finset.univ.image u)

private def meas (q : TableauQuery A V O) : ℕ × ℕ :=
  ((vars q).card, (Fintype.piFinset fun _ : A => vars q).card - q.rows.card)

/-- **The chase terminates.** If every join dependency of `J` is over the input schema, the
converse of the chase step relation for `F` and `J` is well founded. -/
theorem chaseStep_wellFounded (hJ : ∀ j ∈ J, j.IsOver Finset.univ) :
    WellFounded (fun q' q : TableauQuery A V O => ChaseStep F J q q') := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) meas) ?_
    (InvImage.wf meas (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
  intro q' q h
  have hvars : ∀ q : TableauQuery A V O, ∀ w ∈ q.rows, ∀ b, w b ∈ vars q := fun q w hw b =>
    Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
  cases h with
  | @fd f a u v hf ha hu hv hag hne =>
    have hua := hvars q u hu a
    have hva := hvars q v hv a
    have hmax : max (u a) (v a) ∈ vars q := by grind
    let θ := subst (max (u a) (v a)) (min (u a) (v a))
    have hsub : vars (q.map θ) ⊆ (vars q).erase (max (u a) (v a)) := by
      intro z hz
      simp only [vars, TableauQuery.map, Finset.mem_biUnion, Finset.mem_image] at hz
      obtain ⟨_, ⟨w, hw, rfl⟩, b, -, rfl⟩ := hz
      have := hvars q w hw b
      simp only [Function.comp_apply, θ, subst, Finset.mem_erase]
      grind
    exact .left _ _ (lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hmax))
  | @jd j u hj hu hcov =>
    have hV : vars (q.addRow u) = vars q := by
      simp only [vars, TableauQuery.addRow, Finset.biUnion_insert]
      refine Finset.union_eq_right.2 fun z hz => ?_
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨X, hX, hbX⟩ := Finset.mem_sup.mp ((List.foldr_sup_eq_sup_toFinset j.schemes).le
        ((hJ j hj).ge (Finset.mem_univ b)))
      obtain ⟨w, hw, hag⟩ := hcov X (List.mem_toFinset.mp hX)
      exact hag b hbX ▸ hvars q w hw b
    have hcard : (q.addRow u).rows.card = q.rows.card + 1 := Finset.card_insert_of_notMem hu
    have hle : (q.addRow u).rows.card ≤ (Fintype.piFinset fun _ : A => vars (q.addRow u)).card :=
      Finset.card_le_card fun w hw => Fintype.mem_piFinset.2 (hvars _ w hw)
    rw [hV, hcard] at hle
    change Prod.Lex _ _ (meas _) (meas _)
    rw [meas, meas, hV, hcard]
    exact .right _ (by omega)

/-- **Every chasing sequence is finite.** If every join dependency of `J` is over the input
schema, no infinite sequence of chase steps for `F` and `J` starts at `q`. -/
theorem not_exists_infinite_chasingSequence (hJ : ∀ j ∈ J, j.IsOver Finset.univ)
    (q : TableauQuery A V O) :
    ¬ ∃ s : ℕ → TableauQuery A V O, s 0 = q ∧ ∀ n, ChaseStep F J (s n) (s (n + 1)) := by
  rintro ⟨s, -, hs⟩
  obtain ⟨n, hn⟩ := (chaseStep_wellFounded hJ).not_rel_apply_succ s
  exact hn (hs n)

/-- **Every chasing sequence extends to a terminal one.** If every join dependency of `J` is
over the input schema, every `q` reaches a terminal query by finitely many chase steps. -/
theorem exists_terminal (hJ : ∀ j ∈ J, j.IsOver Finset.univ) (q : TableauQuery A V O) :
    ∃ q', Relation.ReflTransGen (ChaseStep F J) q q' ∧ IsTerminal F J q' := by
  refine (chaseStep_wellFounded (F := F) hJ).induction (C := fun q => ∃ q',
    Relation.ReflTransGen (ChaseStep F J) q q' ∧ IsTerminal F J q') q ?_
  intro q ih
  by_cases hterm : IsTerminal F J q
  · exact ⟨q, Relation.ReflTransGen.refl, hterm⟩
  · simp only [IsTerminal, not_forall, not_not] at hterm
    obtain ⟨q', hstep⟩ := hterm
    obtain ⟨q'', hrt, hterm'⟩ := ih q' hstep
    exact ⟨q'', Relation.ReflTransGen.head hstep hrt, hterm'⟩

/-! ### Soundness -/

/-- **A chase step preserves answers on satisfying relations.** If `q'` is obtained from `q` by
one chase step for `F` and `J`, then on every relation `r` over the input schema that
satisfies `F` on `A` and every join dependency of `J`, the answers over `O` agree. -/
theorem ChaseStep.answers_eq [DecidableEq D] {q q' : TableauQuery A V O}
    (h : ChaseStep F J q q') {r : Finset (Tuple A D)} (hr : IsOver Finset.univ r)
    (hF : SatisfiesOn F Finset.univ r) (hJr : ∀ j ∈ J, j.HoldsIn r) :
    q'.answers r = q.answers r := by
  cases h with
  | @fd f a u v hf ha hu hv hag hne =>
    set θ : V → V := subst (max (u a) (v a)) (min (u a) (v a)) with hθ_def
    refine Set.ext fun s => ⟨?_, ?_⟩ <;> rintro ⟨ν, hν, rfl⟩
    · exact ⟨ν ∘ θ, fun w hw => hν _ (Finset.mem_image_of_mem _ hw), rfl⟩
    · have hhold : f.HoldsIn (↑r : Set (Tuple A D)) :=
        hF f.lhs (Finset.subset_univ _) f.rhs (Finset.subset_univ _) (Derives.mem hf)
      have heq : ν (u a) = ν (v a) := by
        apply Option.some.inj
        exact hhold _ (hν u hu) _ (hν v hv) (fun b hb => by simp [valuate, hag b hb]) a ha
      have hθ : ν ∘ θ = ν := by
        funext z
        simp only [hθ_def, Function.comp_apply, subst]
        grind
      refine ⟨ν, fun w hw => ?_, ?_⟩
      · obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hw
        change valuate (ν ∘ θ) w₀ ∈ r
        rw [hθ]
        exact hν w₀ hw₀
      · change _ = valuate (ν ∘ θ) q.summary
        rw [hθ]
  | @jd j u hj hu hcov =>
    refine Set.ext fun s =>
      ⟨fun ⟨ν, hν, hs⟩ => ⟨ν, fun w hw => hν w (Finset.mem_insert_of_mem hw), hs⟩, ?_⟩
    rintro ⟨ν, hν, rfl⟩
    have hJd : joinProjections j.schemes r = r := hJr j hj
    obtain ⟨t, ht⟩ : r.Nonempty := by
      rcases hl : j.schemes with _ | ⟨X, l⟩
      · rw [hl] at hJd
        exact hJd ▸ ⟨_, Finset.mem_singleton_self _⟩
      · obtain ⟨w, hw, -⟩ := hcov X (hl ▸ List.mem_cons_self)
        exact ⟨_, hν w hw⟩
    have hU : schemaUnion j.schemes = Finset.univ := by
      have hOver := isOver_joinProjections hr j.schemes (fun S _ => Finset.subset_univ _)
      rw [hJd] at hOver
      ext b
      exact (hOver t ht b).symm.trans (hr t ht b)
    refine ⟨ν, fun w hw => ?_, rfl⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hJd.le (valuate_mem_joinProjections hr hU hν hcov)
    · exact hν w hw

/-- **Chasing preserves answers on satisfying relations.** If `q'` is reached from `q` by
finitely many chase steps, the answers over `O` agree on every relation `r` over the input
schema satisfying `F` on `A` and every join dependency of `J`. -/
theorem answers_eq_of_reflTransGen [DecidableEq D] {q q' : TableauQuery A V O}
    (h : Relation.ReflTransGen (ChaseStep F J) q q') {r : Finset (Tuple A D)}
    (hr : IsOver Finset.univ r) (hF : SatisfiesOn F Finset.univ r)
    (hJr : ∀ j ∈ J, j.HoldsIn r) :
    q'.answers r = q.answers r := by
  induction h with
  | refl => rfl
  | tail _ hs ih => rw [hs.answers_eq hr hF hJr, ih]

end Cslib.Databases.TableauChase
