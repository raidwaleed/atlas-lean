/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueriesConstants
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# Minimizations and cores of conjunctive queries, and containment of unions

This file works with the conjunctive queries with constants of
`CSLibExt.Databases.ConjunctiveQueriesConstants` (`WithConstants.Query`), their containment
`WithConstants.Contained` and their homomorphisms `WithConstants.Hom`, and does not change them.
Assignments range over all of `ℕ`.

The source results are stated for *admissible* queries over a schema (`Query.Admissible`): a
nonempty body, a head made of variables (repetitions allowed), every head variable occurring
in the body, and every body atom naming a relation of the schema with its arity. Constants may
occur in body atoms. The native `Query` type is broader (empty bodies, head constants, head
variables missing from the body, arbitrary arities); the results on minimizations and cores
assume `Query.Admissible`.

* `Query.atoms`, `Query.size`: the atom set and its size; a repeated body atom counts once.
* `Query.Admissible.of_equivalent`: a query equivalent to an admissible one is admissible, so
  `isMinimization_iff_native` compares a minimization with all native equivalent queries.
* `IsMinimization`, `IsCore`: minimizations and cores (fewest atoms among admissible equivalent
  queries; a sub-body receiving a head-fixing homomorphism that admits none to a smaller one).
* `exists_isCore`, `IsCore.isMinimization`, `exists_isMinimization_sub`: existence of cores, and
  every core of an admissible query is a minimization of it.
* `Iso`, `IsMinimization.iso`, `IsCore.iso`: minimizations, and cores, are unique up to
  isomorphism (variable renaming, constants fixed). Homomorphisms both ways without the inverse
  conditions give only equivalence (`equivalent_iff_hom`).
* `UContained`, `ucontained_iff`: a union of queries is contained in another exactly when each
  of its disjuncts is contained in some disjunct of the other; nonempty unions of admissible
  queries with one shared head list (`UCQAdmissible`) are a special case.

Algorithms for computing cores, cores of unions and complexity bounds are not treated here.

## References

* M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
  Data*, preliminary version of 19 August 2022: Definitions 12.1, 16.1, 16.2 and 28.1,
  Example 16.3, Proposition 16.4, Lemma 16.5, Proposition 16.7, Lemma 16.8, Corollary 16.9 and
  Proposition 29.1.
* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Section 6.2 (Theorem 6.2.6, Proposition 6.2.9) and Exercise 6.14.
* A. K. Chandra and P. M. Merlin, *Optimal implementation of conjunctive queries in relational
  data bases*, Proceedings of the 9th Annual ACM Symposium on Theory of Computing (STOC), 1977,
  77–90, doi:10.1145/800105.803397.
* Y. Sagiv and M. Yannakakis, *Equivalences among relational expressions with the union and
  difference operators*, Journal of the ACM 27(4), 1980, 633–655, doi:10.1145/322217.322221.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

/-- Whether a term is a variable: `true` for `var v` and `false` for `const c`. -/
def Term.isVar : Term → Bool
  | .var _ => true
  | .const _ => false

/-- Substituting by `h` and then by `g` is substituting by the composite map
`v ↦ (h v).subst g`, for every term; constants are fixed throughout. -/
theorem Term.subst_subst (h g : ℕ → Term) (t : Term) :
    (t.subst h).subst g = t.subst fun v => (h v).subst g := by
  cases t <;> rfl

/-- Substituting every variable by itself is the identity on terms. -/
theorem Term.subst_var (t : Term) : t.subst Term.var = t := by
  cases t <;> rfl

/-- **Identity homomorphism.** Every query maps to itself by the map sending each variable to
itself. -/
theorem Hom.refl (Q : Query) : Hom Q Q Term.var := by
  refine ⟨List.map_id'' Term.subst_var Q.head, ?_⟩
  intro a ha
  rw [List.map_id'' Term.subst_var]
  exact ha

/-- **Homomorphisms compose.** If `h` maps `Q₁` to `Q₂` and `g` maps `Q₂` to `Q₃` (heads onto
heads, body atoms to body atoms, constants fixed), then `v ↦ (h v).subst g` maps `Q₁` to `Q₃`.
No hypothesis on the queries is needed. -/
theorem Hom.comp {Q₁ Q₂ Q₃ : Query} {h g : ℕ → Term} (hh : Hom Q₁ Q₂ h) (hg : Hom Q₂ Q₃ g) :
    Hom Q₁ Q₃ (fun v => (h v).subst g) := by
  have hc : Term.subst g ∘ Term.subst h = Term.subst fun v => (h v).subst g :=
    funext fun t => Term.subst_subst h g t
  constructor
  · rw [← hg.1, ← hh.1, List.map_map, hc]
  · intro a ha
    have hmem := hg.2 _ (hh.2 a ha)
    simpa [List.map_map, hc] using hmem

/-- A relational schema: a finite set `rels` of relation names, each relation `r ∈ rels` with
the arity `arity r`. The values of `arity` outside `rels` play no role. -/
structure Schema where
  /-- The relation names of the schema. -/
  rels : Finset ℕ
  /-- The arity of each relation name of the schema. -/
  arity : ℕ → ℕ

/-- **Admissible conjunctive queries over a schema.** A query `Q` is admissible over `S` when its
body has at least one atom, every head term is a variable (a variable may repeat), every head
term occurs in some body atom, and every body atom names a relation of `S` and has its arity.
Constants may occur in body atoms; a Boolean query has the empty head. -/
structure Query.Admissible (S : Schema) (Q : Query) : Prop where
  /-- The body has at least one atom. -/
  body_ne_nil : Q.body ≠ []
  /-- Every head term is a variable. -/
  head_isVar : ∀ t ∈ Q.head, t.isVar
  /-- Every head term occurs in some body atom. -/
  head_mem_body : ∀ t ∈ Q.head, ∃ a ∈ Q.body, t ∈ a.2
  /-- Every body atom names a relation of the schema and has its arity. -/
  body_typed : ∀ a ∈ Q.body, a.1 ∈ S.rels ∧ a.2.length = S.arity a.1

/-- The atom set of `Q`: its body atoms as a finite set. A repeated body atom counts once. -/
def Query.atoms (Q : Query) : Finset (ℕ × List Term) :=
  Q.body.toFinset

/-- The size of `Q`: its number of distinct body atoms, `Q.body.toFinset.card`. A repeated body
atom counts once. -/
def Query.size (Q : Query) : ℕ :=
  Q.atoms.card

/-- Equivalence of queries with constants: each is contained in the other, on every database,
with assignments ranging over all of `ℕ`. -/
def Equivalent (Q Q' : Query) : Prop :=
  Contained Q Q' ∧ Contained Q' Q

/-- Equivalence is homomorphisms both ways: `Q` and `Q'` are equivalent exactly when some
homomorphism maps `Q'` to `Q` and some homomorphism maps `Q` to `Q'`. No hypothesis on the
queries is needed. -/
theorem equivalent_iff_hom (Q Q' : Query) :
    Equivalent Q Q' ↔ (∃ h, Hom Q' Q h) ∧ ∃ g, Hom Q Q' g :=
  and_congr (contained_iff_hom Q Q') (contained_iff_hom Q' Q)

/-- Equivalence of queries with constants is symmetric. -/
theorem Equivalent.symm {Q Q' : Query} (h : Equivalent Q Q') : Equivalent Q' Q :=
  ⟨h.2, h.1⟩

/-- Equivalence of queries with constants is transitive: satisfying assignments and head
equations compose. -/
theorem Equivalent.trans {Q Q' Q'' : Query} (h1 : Equivalent Q Q')
    (h2 : Equivalent Q' Q'') : Equivalent Q Q'' := by
  refine ⟨fun D σ hσ => ?_, fun D σ hσ => ?_⟩
  · obtain ⟨τ, hτ, hh1⟩ := h1.1 D σ hσ
    obtain ⟨υ, hυ, hh2⟩ := h2.1 D τ hτ
    exact ⟨υ, hυ, hh2.trans hh1⟩
  · obtain ⟨τ, hτ, hh1⟩ := h2.2 D σ hσ
    obtain ⟨υ, hυ, hh2⟩ := h1.2 D τ hτ
    exact ⟨υ, hυ, hh2.trans hh1⟩

/-- **Admissibility is closed under equivalence.** If `Q` is admissible over `S` and `Q'` is
equivalent to `Q`, then `Q'` is admissible over `S`: its body is nonempty, its head is made of
variables that occur in its body, and its body atoms name relations of `S` with their arities. -/
theorem Query.Admissible.of_equivalent {S : Schema} {Q Q' : Query} (hQ : Q.Admissible S)
    (hE : Equivalent Q Q') : Q'.Admissible S := by
  obtain ⟨⟨h, hh⟩, ⟨g, hg⟩⟩ := (equivalent_iff_hom Q Q').mp hE
  refine ⟨fun hempty => ?_, fun t ht => ?_, fun t ht => ?_, fun a ha => by
    simpa using hQ.body_typed _ (hh.2 a ha)⟩
  · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hQ.body_ne_nil
    simpa [hempty] using hg.2 a ha
  · have hmem := hQ.head_isVar _ (hh.1 ▸ List.mem_map_of_mem ht)
    cases t with
    | var v => rfl
    | const c => exact hmem
  · rw [← hg.1] at ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    obtain ⟨a, ha, hmem⟩ := hQ.head_mem_body _ hs
    exact ⟨_, hg.2 a ha, List.mem_map_of_mem hmem⟩

/-- **Minimization.** `Q'` is a minimization of `Q` over the schema `S` when `Q'` is admissible
over `S`, is equivalent to `Q`, and has at most as many distinct atoms as every admissible query
over `S` equivalent to `Q'`. -/
def IsMinimization (S : Schema) (Q' Q : Query) : Prop :=
  Q'.Admissible S ∧ Equivalent Q Q' ∧
    ∀ Q'' : Query, Q''.Admissible S → Equivalent Q' Q'' → Q'.size ≤ Q''.size

/-- **The source and native comparison classes agree.** For a query `Q` admissible over `S`,
`Q'` is a minimization of `Q` over `S` exactly when `Q'` is equivalent to `Q` and has at most as
many distinct atoms as every native query equivalent to `Q'`, admissible or not. -/
theorem isMinimization_iff_native {S : Schema} {Q Q' : Query} (hQ : Q.Admissible S) :
    IsMinimization S Q' Q ↔
      Equivalent Q Q' ∧ ∀ Q'' : Query, Equivalent Q' Q'' → Q'.size ≤ Q''.size := by
  constructor
  · rintro ⟨hAdm, hE, hmin⟩
    exact ⟨hE, fun Q'' hE' => hmin Q'' (hAdm.of_equivalent hE') hE'⟩
  · rintro ⟨hE, hmin⟩
    exact ⟨hQ.of_equivalent hE, hE, fun Q'' _ hE' => hmin Q'' hE'⟩

/-- A query maps back by the identity when it shares the head list and its atoms are
included. -/
private theorem hom_var_of_head_atoms {Q' Q : Query} (hhead : Q'.head = Q.head)
    (hsub : Q'.atoms ⊆ Q.atoms) : Hom Q' Q Term.var := by
  constructor
  · rw [List.map_id'' Term.subst_var, hhead]
  · intro a ha
    rw [List.map_id'' Term.subst_var]
    exact List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr ha))

/-- The image of `Q''` under `g`, with head list `H`: each body atom `a` of `Q''` becomes
`(a.1, a.2.map (Term.subst g))`. Used for minimization arguments. -/
private def imageQuery (H : List Term) (Q'' : Query) (g : ℕ → Term) : Query :=
  ⟨H, Q''.body.map fun a => (a.1, a.2.map (Term.subst g))⟩

/-- The atoms of the image of `Q''` under a homomorphism into `Q'` are atoms of `Q'`. -/
private theorem imageQuery_atoms_subset {H : List Term} {Q' Q'' : Query} {g : ℕ → Term}
    (hg : Hom Q'' Q' g) : (imageQuery H Q'' g).atoms ⊆ Q'.atoms := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact List.mem_toFinset.mpr (hg.2 a ha)

/-- The image of `Q''` has at most as many distinct atoms as `Q''`, since its atoms are the
image of the atoms of `Q''` under the atom map. -/
private theorem imageQuery_card_le {H : List Term} {Q'' : Query} {g : ℕ → Term} :
    (imageQuery H Q'' g).atoms.card ≤ Q''.atoms.card := by
  rw [show (imageQuery H Q'' g).atoms = Q''.atoms.image fun a => (a.1, a.2.map (Term.subst g)) by
    ext; simp [Query.atoms, imageQuery]]
  exact Finset.card_image_le

/-- The homomorphism into the image: `Q''` maps to its own image under `g`. -/
private theorem imageQuery_hom {Q' Q'' : Query} {g : ℕ → Term} (hg : Hom Q'' Q' g) :
    Hom Q'' (imageQuery Q'.head Q'' g) g :=
  ⟨hg.1, fun a ha => List.mem_map.mpr ⟨a, ha, rfl⟩⟩

/-- The image of `Q''` under a homomorphism into a minimal query `Q'` covers all atoms of
`Q'`: it is equivalent to `Q'` and admissible, so minimality forces the atom sets equal. -/
private theorem imageQuery_atoms_eq {S : Schema} {Q' Q'' : Query} {hm hr : ℕ → Term}
    (hh : Hom Q'' Q' hm) (hrh : Hom Q' Q'' hr)
    (hmin : ∀ M : Query, M.Admissible S → Equivalent Q' M → Q'.size ≤ M.size)
    (hadm : Q'.Admissible S) :
    (imageQuery Q'.head Q'' hm).atoms = Q'.atoms := by
  have hsub : (imageQuery Q'.head Q'' hm).atoms ⊆ Q'.atoms := imageQuery_atoms_subset hh
  have hequiv : Equivalent Q' (imageQuery Q'.head Q'' hm) := (equivalent_iff_hom _ _).mpr
    ⟨⟨_, hom_var_of_head_atoms rfl hsub⟩, ⟨_, hrh.comp (imageQuery_hom hh)⟩⟩
  exact Finset.eq_of_subset_of_card_le hsub (hmin _ (hadm.of_equivalent hequiv) hequiv)

/-- **Core.** `Q'` is a core of `Q` when `Q'` has the head list of `Q`, the atoms of `Q'` are
atoms of `Q`, some homomorphism maps `Q` to `Q'` (so it fixes the head), and no homomorphism
maps `Q'` to a query with the same head list whose atom set is a proper subset of that of
`Q'`. -/
def IsCore (Q' Q : Query) : Prop :=
  Q'.head = Q.head ∧ Q'.atoms ⊆ Q.atoms ∧ (∃ h, Hom Q Q' h) ∧
    ∀ Q'' : Query, Q''.head = Q'.head → Q''.atoms ⊂ Q'.atoms → ¬ ∃ h, Hom Q' Q'' h

/-- Every query has a core: descend to a proper sub-atom-set target while one receives a
homomorphism. Strong induction on the number of distinct atoms. -/
private theorem exists_core_of (Q : Query) : ∃ C, IsCore C Q := by
  induction hn : Q.size using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
    by_cases hmin : ∀ Q'' : Query, Q''.head = Q.head → Q''.atoms ⊂ Q.atoms → ¬∃ h, Hom Q Q'' h
    · exact ⟨Q, rfl, Finset.Subset.rfl, ⟨_, Hom.refl Q⟩, hmin⟩
    · simp only [not_forall, not_not] at hmin
      obtain ⟨Q'', hhead, hsub, _, hhom⟩ := hmin
      obtain ⟨C, hC⟩ := ih _ (hn ▸ Finset.card_lt_card hsub) Q'' rfl
      obtain ⟨_, hhom'⟩ := hC.2.2.1
      exact ⟨C, hC.1.trans hhead, hC.2.1.trans hsub.subset, ⟨_, hhom.comp hhom'⟩, hC.2.2.2⟩

/-- **Every admissible query has a core.** For a query `Q` admissible over `S`, some core of `Q`
exists, and it is admissible over `S`. -/
theorem exists_isCore {S : Schema} {Q : Query} (hQ : Q.Admissible S) :
    ∃ Q', IsCore Q' Q ∧ Q'.Admissible S := by
  obtain ⟨C, hC⟩ := exists_core_of Q
  refine ⟨C, hC, hQ.of_equivalent ((equivalent_iff_hom _ _).mpr ?_)⟩
  exact ⟨⟨_, hom_var_of_head_atoms hC.1 hC.2.1⟩, hC.2.2.1⟩

/-- **Every core is a minimization.** If `Q` is admissible over `S` and `Q'` is a core of `Q`,
then `Q'` is a minimization of `Q` over `S`. -/
theorem IsCore.isMinimization {S : Schema} {Q Q' : Query} (hQ : Q.Admissible S)
    (hC : IsCore Q' Q) : IsMinimization S Q' Q := by
  refine (isMinimization_iff_native hQ).mpr ⟨(equivalent_iff_hom _ _).mpr
    ⟨⟨_, hom_var_of_head_atoms hC.1 hC.2.1⟩, hC.2.2.1⟩, fun Q'' hE => ?_⟩
  obtain ⟨⟨g, hg⟩, ⟨h', hh'⟩⟩ := (equivalent_iff_hom Q' Q'').mp hE
  by_contra hcon
  refine hC.2.2.2 (imageQuery Q'.head Q'' g) rfl
    ((imageQuery_atoms_subset hg).ssubset_of_ne fun heq => hcon ?_)
    ⟨_, hh'.comp (imageQuery_hom hg)⟩
  rw [Query.size, ← heq]
  exact imageQuery_card_le

/-- **Minimization by removing atoms.** Every query `Q` admissible over `S` has a minimization
over `S` with the head list of `Q` and a subset of the atoms of `Q`. -/
theorem exists_isMinimization_sub {S : Schema} {Q : Query} (hQ : Q.Admissible S) :
    ∃ Q', Q'.head = Q.head ∧ Q'.atoms ⊆ Q.atoms ∧ IsMinimization S Q' Q := by
  obtain ⟨Q', hC, -⟩ := exists_isCore hQ
  exact ⟨Q', hC.1, hC.2.1, hC.isMinimization hQ⟩

/-- The variable of a term, if it is one: `some v` for `var v`, `none` for a constant. -/
private def Term.getVar? : Term → Option ℕ
  | .var v => some v
  | .const _ => none

/-- A term has variable `v` exactly when it is `var v`. -/
private theorem Term.getVar?_eq_some {t : Term} {v : ℕ} :
    t.getVar? = some v ↔ t = .var v := by
  cases t <;> simp [Term.getVar?]

/-- The variables occurring in `Q`, in its head or in its body atoms, as a finite set. -/
private def Query.vars (Q : Query) : Finset ℕ :=
  ((Q.head ++ Q.body.flatMap (fun a => a.2)).filterMap Term.getVar?).toFinset

/-- The variable `v` occurs in `Q`, in its head or in one of its body atoms. -/
def Query.HasVar (Q : Query) (v : ℕ) : Prop :=
  Term.var v ∈ Q.head ∨ ∃ a ∈ Q.body, Term.var v ∈ a.2

/-- Membership in the variable set is the `HasVar` predicate. -/
private theorem mem_vars_iff {Q : Query} {v : ℕ} : v ∈ Q.vars ↔ Q.HasVar v := by
  simp [Query.vars, Query.HasVar, Term.getVar?_eq_some]

/-- Every variable of `Q'` is hit by `hm` from a variable of `Q''`, when the image of `Q''`
under `hm` covers all atoms of `Q'`. -/
private theorem hit_of_atoms_eq {S : Schema} {Q' Q'' : Query} {hm : ℕ → Term}
    (hadm : Q'.Admissible S)
    (hatoms : (imageQuery Q'.head Q'' hm).atoms = Q'.atoms) :
    ∀ w ∈ Q'.vars, ∃ u ∈ Q''.vars, hm u = .var w := by
  intro w hw
  obtain ⟨a, ha, hmem⟩ : ∃ a ∈ Q'.body, Term.var w ∈ a.2 :=
    (mem_vars_iff.mp hw).elim (hadm.head_mem_body _) id
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp
    (List.mem_toFinset.mp (hatoms.symm.subset (List.mem_toFinset.mpr ha)))
  obtain ⟨t, ht, hteq⟩ := List.mem_map.mp hmem
  cases t with
  | var u => exact ⟨u, mem_vars_iff.mpr (Or.inr ⟨b, hb, ht⟩), hteq⟩
  | const c => simp [Term.subst] at hteq

/-- **Isomorphism.** `Q₁` and `Q₂` are isomorphic when a homomorphism `h` maps `Q₁` to `Q₂`, a
homomorphism `g` maps `Q₂` to `Q₁`, `h` sends every variable occurring in `Q₁` to a variable
that `g` sends back, and `g` sends every variable occurring in `Q₂` to a variable that `h` sends
back. Constants are fixed by both maps. -/
def Iso (Q₁ Q₂ : Query) : Prop :=
  ∃ h g : ℕ → Term, Hom Q₁ Q₂ h ∧ Hom Q₂ Q₁ g ∧
    (∀ v, Q₁.HasVar v → ∃ w, h v = .var w ∧ g w = .var v) ∧
    (∀ w, Q₂.HasVar w → ∃ v, g w = .var v ∧ h v = .var w)

/-- Isomorphic queries are equivalent. -/
theorem Iso.equivalent {Q₁ Q₂ : Query} (hI : Iso Q₁ Q₂) : Equivalent Q₁ Q₂ := by
  obtain ⟨h, g, hh, hg, -, -⟩ := hI
  exact ⟨(contained_iff_hom Q₁ Q₂).mpr ⟨g, hg⟩, (contained_iff_hom Q₂ Q₁).mpr ⟨h, hh⟩⟩

/-- **Minimizations are unique up to isomorphism.** If `Q₁` and `Q₂` are minimizations over `S`
of the same query `Q`, then `Q₁` and `Q₂` are isomorphic. Minimizations are admissible over `S`
by definition. -/
theorem IsMinimization.iso {S : Schema} {Q Q₁ Q₂ : Query} (h₁ : IsMinimization S Q₁ Q)
    (h₂ : IsMinimization S Q₂ Q) : Iso Q₁ Q₂ := by
  obtain ⟨hadm₁, heq₁, hmin₁⟩ := h₁
  obtain ⟨hadm₂, heq₂, hmin₂⟩ := h₂
  obtain ⟨⟨g, hg⟩, ⟨h, hh⟩⟩ := (equivalent_iff_hom Q₁ Q₂).mp (heq₁.symm.trans heq₂)
  have hatoms := imageQuery_atoms_eq hh hg hmin₂ hadm₂
  -- `k` is a section of `h` over the variables of `Q₂`, and `l` one of `g` over those of `Q₁`.
  choose! k hk using hit_of_atoms_eq hadm₂ hatoms
  choose! l hl using hit_of_atoms_eq hadm₁ (imageQuery_atoms_eq hg hh hmin₁ hadm₁)
  have hcard : Q₁.vars.card ≤ Q₂.vars.card :=
    Finset.card_le_card_of_injOn l (fun v hv => (hl v hv).1) fun v hv w hw e =>
      Term.var.inj (by rw [← (hl v hv).2, e, (hl w hw).2])
  have himage : Q₂.vars.image k = Q₁.vars := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun w hw => (hk w hw).1) ?_
    rwa [Finset.card_image_of_injOn fun v hv w hw e =>
      Term.var.inj (by rw [← (hk v hv).2, e, (hk w hw).2])]
  -- So `h` is a bijection between the variables, with inverse `k`.
  have hinv : ∀ v, Q₁.HasVar v → ∃ w, h v = .var w ∧ k w = v := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (himage ▸ mem_vars_iff.mpr hv)
    exact ⟨w, (hk w hw).2, rfl⟩
  have hback : ∀ ts : List Term, (∀ v, .var v ∈ ts → Q₁.HasVar v) →
      (ts.map (Term.subst h)).map (Term.subst fun w => .var (k w)) = ts := by
    intro ts hts
    rw [List.map_map]
    refine (List.map_congr_left fun t ht => ?_).trans (List.map_id ts)
    cases t with
    | const c => rfl
    | var v =>
      obtain ⟨w, hw, hkw⟩ := hinv v (hts v ht)
      simp [Term.subst, hw, hkw]
  refine ⟨h, fun w => .var (k w), hh, ⟨?_, fun b hb => ?_⟩, fun v hv => ?_, fun w hw => ?_⟩
  · rw [← hh.1]
    exact hback _ fun v hv => Or.inl hv
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp
      (List.mem_toFinset.mp (hatoms.symm.subset (List.mem_toFinset.mpr hb)))
    rw [hback a.2 fun v hv => Or.inr ⟨a, ha, hv⟩]
    exact ha
  · obtain ⟨w, hw, hkw⟩ := hinv v hv
    exact ⟨w, hw, congrArg _ hkw⟩
  · exact ⟨k w, rfl, (hk w (mem_vars_iff.mpr hw)).2⟩

/-- **Cores are unique up to isomorphism.** If `Q` is admissible over `S` and `Q₁` and `Q₂` are
cores of `Q`, then `Q₁` and `Q₂` are isomorphic. -/
theorem IsCore.iso {S : Schema} {Q Q₁ Q₂ : Query} (hQ : Q.Admissible S) (h₁ : IsCore Q₁ Q)
    (h₂ : IsCore Q₂ Q) : Iso Q₁ Q₂ := by
  exact (h₁.isMinimization hQ).iso (h₂.isMinimization hQ)

/-- The answer set of a union `U` of queries on `D`: the tuples that are answers of some
disjunct of `U`, with assignments ranging over all of `ℕ`. -/
def uanswers (D : DB) (U : List Query) : Set (List ℕ) :=
  {t | ∃ q ∈ U, t ∈ answers D q}

/-- Containment of unions of queries: on every database, every answer of the union `U` is an
answer of the union `U'`. -/
def UContained (U U' : List Query) : Prop :=
  ∀ D : DB, uanswers D U ⊆ uanswers D U'

/-- **Unions of conjunctive queries over a schema, with a shared head.** The list `U` is a union
over `S` with head list `H` when it has at least one disjunct, every disjunct is admissible over
`S`, and every disjunct has exactly the head list `H`, repetitions included. Equal head length
alone does not suffice. -/
structure UCQAdmissible (S : Schema) (H : List Term) (U : List Query) : Prop where
  /-- The union has at least one disjunct. -/
  ne_nil : U ≠ []
  /-- Every disjunct is admissible over the schema. -/
  admissible : ∀ q ∈ U, q.Admissible S
  /-- Every disjunct has the head list `H`. -/
  head_eq : ∀ q ∈ U, q.head = H

/-- **Containment of unions of conjunctive queries.** The following are equivalent: (1) on every
database, every answer of `U` is an answer of `U'`; (2) for each disjunct `q` of `U`, some
disjunct `q'` of `U'` contains `q` on every database. Unions of conjunctive queries over a schema
with a shared head list (`UCQAdmissible`) are a special case. -/
theorem ucontained_iff (U U' : List Query) :
    UContained U U' ↔ ∀ q ∈ U, ∃ q' ∈ U', Contained q q' := by
  constructor
  · intro hU q hq
    obtain ⟨q', hq', hmem⟩ :=
      hU (canonDB ((q.consts ++ U'.flatMap Query.consts).sum + 1) q)
        ⟨q, hq, _, satisfies_canonDB _ q, rfl⟩
    refine ⟨q', hq', (contained_iff_mem_answers_canonDB q q' _ fun c hc =>
      Nat.lt_succ_of_le (List.le_sum_of_mem ?_)).mpr hmem⟩
    simp only [List.mem_append, List.mem_flatMap] at hc ⊢
    exact hc.imp_right fun h => ⟨q', hq', h⟩
  · rintro h D t ⟨q, hq, hmem⟩
    obtain ⟨q', hq', hC⟩ := h q hq
    exact ⟨q', hq', (contained_iff_answers_subset q q').mp hC D hmem⟩

/-- **Containment of unions by homomorphisms.** A union `U` of queries is contained in a union
`U'` exactly when for every disjunct `q` of `U` some homomorphism maps some disjunct of `U'` to
`q`. Unions over a schema with a shared head list (`UCQAdmissible`) are a special case. -/
theorem ucontained_iff_hom (U U' : List Query) :
    UContained U U' ↔ ∀ q ∈ U, ∃ q' ∈ U', ∃ h, Hom q' q h := by
  simp only [ucontained_iff, contained_iff_hom]

end Cslib.Databases.ConjunctiveQueries.WithConstants
