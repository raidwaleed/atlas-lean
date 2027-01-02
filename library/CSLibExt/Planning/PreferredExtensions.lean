/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.AbstractArgumentation
public import Mathlib.Order.Directed
public import Mathlib.Order.Zorn

/-!
# Preferred and stable extensions of argumentation frameworks

Every argumentation framework has a preferred extension: the admissible sets form a complete partial
order under inclusion, with least element $\emptyset$ and the union as least upper bound of a
directed family, so every admissible set lies in a preferred extension. A stable extension, a
conflict-free set that attacks every argument outside it, is preferred, but need not exist.

**Setting.** Argumentation frameworks, attacks, conflict-free, acceptable and admissible sets
and preferred extensions are those of `AbstractArgumentation`: a framework is a `Digraph A` on any
type of arguments, finite or not. A family of sets is directed when it is nonempty and contains an
upper bound of each pair of its members (`Set.Nonempty` and `DirectedOn (· ⊆ ·)`).

* `acceptable_mono`, `admissible_insert_and_acceptable`: acceptability grows with the set, and the
  fundamental lemma.
* `admissible_sUnion`, `admissible_directedComplete`: the union of a directed family of admissible
  sets is admissible and is its least upper bound, and $\emptyset$ is the least admissible set.
* `exists_preferredExtension_superset`, `exists_preferredExtension`: every admissible set lies in a
  preferred extension, and every framework has one.
* `StableExtension`, `stableExtension_iff`, `StableExtension.preferredExtension`: stable
  extensions, their fixed-point form, and they are preferred.
* `exists_preferredExtension_not_stableExtension`: one self-attacking argument; $\emptyset$ is
  preferred and there is no stable extension.
* `nixonDiamond_extensions`: in the Nixon diamond the preferred and the stable extensions are the
  two singletons.

**Further correspondences.** The framework of the logic program
$p \leftarrow \mathrm{not}\ p$ is the self-attacking one. Frameworks built from cooperative games,
stable-marriage instances and default theories relate stable extensions respectively to
von Neumann–Morgenstern solutions, stable marriages and Reiter's extensions.

## References

* P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic reasoning,
  logic programming and n-person games*, Artificial Intelligence 77 (1995), Section 2.1, Lemma 10,
  Theorem 11, Corollary 12, Definition 13, Lemmas 14 and 15, in substance.
* S. Abramsky and A. Jung, *Domain Theory*, Handbook of Logic in Computer Science, vol. 3 (1994),
  Definitions 2.1.8 and 2.1.13, in substance.
-/

@[expose] public section

namespace Cslib.Planning.Argumentation

variable {A : Type*} (G : Digraph A)

/-- **Stable extensions.** In an argumentation framework, a conflict-free set of arguments that
attacks every argument not in it.

Source: P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995), Section 2.1,
Definition 13, in substance. Introduced here, as notation: this definition. -/
def StableExtension (S : Set A) : Prop :=
  ConflictFree G S ∧ ∀ a ∉ S, Attacks G S a

variable {G}

-- Attacking is monotone in the attacking set.
private theorem attacks_mono {S T : Set A} (h : S ⊆ T) {b : A} (hb : Attacks G S b) :
    Attacks G T b := hb.imp fun _ => And.imp_left (@h _)

/-- **In an argumentation framework, an argument acceptable with respect to $S$ is acceptable with
respect to every superset of $S$.**

Source: derived here. -/
theorem acceptable_mono {S T : Set A} (h : S ⊆ T) {a : A} (ha : Acceptable G S a) :
    Acceptable G T a := fun b hb => attacks_mono h (ha b hb)

/-- **Fundamental lemma.** In an argumentation framework, let $S$ be admissible and let $a$ and $a'$
be acceptable with respect to $S$. Then $S \cup \{a\}$ is admissible and $a'$ is acceptable with
respect to $S \cup \{a\}$.

Source: P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995), Section 2.1,
Lemma 10, in substance. Derived here: this statement. -/
theorem admissible_insert_and_acceptable {S : Set A} {a a' : A} (hS : Admissible G S)
    (ha : Acceptable G S a) (ha' : Acceptable G S a') :
    Admissible G (insert a S) ∧ Acceptable G (insert a S) a' := by
  have hsub : S ⊆ insert a S := Set.subset_insert a S
  -- no member of `S` attacks `a`
  have hnot : ¬ Attacks G S a := by
    rintro ⟨z, hz, hza⟩
    exact hS.1 z hz (ha z hza)
  refine ⟨⟨?_, ?_⟩, acceptable_mono hsub ha'⟩
  · rintro x (rfl | hx) ⟨y, rfl | hy, hyx⟩
    exacts [hnot (ha _ hyx), hnot ⟨y, hy, hyx⟩, hnot (hS.2 x hx _ hyx), hS.1 x hx ⟨y, hy, hyx⟩]
  · rintro x (rfl | hx)
    exacts [acceptable_mono hsub ha, acceptable_mono hsub (hS.2 x hx)]

/-- **In an argumentation framework, the union of a family of admissible sets that is directed under
inclusion is admissible.** The empty family has the empty union.

Source: P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995), Section 2.1,
Theorem 11, in substance. Derived here: this statement. -/
theorem admissible_sUnion {D : Set (Set A)} (hD : DirectedOn (· ⊆ ·) D)
    (hadm : ∀ S ∈ D, Admissible G S) : Admissible G (⋃₀ D) := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨S, hS, hx⟩ ⟨y, ⟨T, hT, hy⟩, hyx⟩
    obtain ⟨U, hU, hSU, hTU⟩ := hD S hS T hT
    exact (hadm U hU).1 x (hSU hx) ⟨y, hTU hy, hyx⟩
  · rintro x ⟨S, hS, hx⟩
    exact acceptable_mono (Set.subset_sUnion_of_mem hS) ((hadm S hS).2 x hx)

/-- **The admissible sets of an argumentation framework form a complete partial order under
inclusion:** $\emptyset$ is the least admissible set, and every nonempty directed family of
admissible sets has its union, which is admissible, as least upper bound.

Source: P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995), Section 2.1,
Theorem 11 (1), in substance; S. Abramsky and A. Jung, *Domain Theory*, Handbook of Logic in
Computer Science, vol. 3 (1994), Definitions 2.1.8 and 2.1.13, in substance. Derived here: this
statement. -/
theorem admissible_directedComplete :
    IsLeast {S | Admissible G S} ∅ ∧
      ∀ D : Set (Set A), D.Nonempty → DirectedOn (· ⊆ ·) D → (∀ S ∈ D, Admissible G S) →
        Admissible G (⋃₀ D) ∧ IsLUB D (⋃₀ D) := by
  refine ⟨⟨admissible_empty G, fun S _ => Set.empty_subset S⟩, fun D _ hD hadm =>
    ⟨admissible_sUnion hD hadm, ?_⟩⟩
  exact ⟨fun S hS => Set.subset_sUnion_of_mem hS, fun T hT => Set.sUnion_subset hT⟩

/-- **In an argumentation framework, every admissible set is contained in some preferred
extension.**

Source: P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995), Section 2.1,
Theorem 11 (2), in substance. Derived here: this statement. -/
theorem exists_preferredExtension_superset {S : Set A} (hS : Admissible G S) :
    ∃ P, S ⊆ P ∧ PreferredExtension G P :=
  zorn_subset_nonempty {T | Admissible G T} (fun c hc hchain _ => ⟨⋃₀ c,
    admissible_sUnion hchain.directedOn hc, fun _ => Set.subset_sUnion_of_mem⟩) S hS

/-- **Every argumentation framework has a preferred extension.**

Source: P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995), Section 2.1,
Corollary 12, in substance. Derived here: this statement. -/
theorem exists_preferredExtension (G : Digraph A) : ∃ P, PreferredExtension G P :=
  (exists_preferredExtension_superset (admissible_empty G)).imp fun _ => And.right

/-- **In an argumentation framework, a set $S$ is a stable extension exactly when $S$ is the set of
arguments not attacked by $S$.**

Source: P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995), Section 2.1,
Definition 13, in substance. Derived here: this statement. -/
theorem stableExtension_iff {S : Set A} :
    StableExtension G S ↔ S = {a | ¬ Attacks G S a} := by
  rw [Set.Subset.antisymm_iff]
  exact and_congr Iff.rfl (forall_congr' fun _ => not_imp_comm)

/-- **In an argumentation framework, every stable extension is a preferred extension.**

Source: P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995), Section 2.1,
Lemma 14, in substance. Derived here: this statement. -/
theorem StableExtension.preferredExtension {S : Set A} (h : StableExtension G S) :
    PreferredExtension G S := by
  refine ⟨⟨h.1, fun a ha b hba => h.2 b fun hb => h.1 a ha ⟨b, hb, hba⟩⟩, fun T hT hST x hx => ?_⟩
  by_contra hxS
  exact hT.1 x hx (attacks_mono hST (h.2 x hxS))

/-! ### A self-attacking argument -/

-- One argument that attacks itself.
private def selfAttack : Digraph Unit := ⟨fun _ _ => True⟩

/-- **For one argument that attacks itself, $\emptyset$ is a preferred extension and there is no
stable extension.** So a preferred extension need not be stable, and stable extensions need not
exist.

Source: P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995), Section 2.1,
Lemma 15 and its counterexample, in substance. Derived here: this example. -/
theorem exists_preferredExtension_not_stableExtension :
    ∃ G : Digraph Unit, PreferredExtension G ∅ ∧ ∀ S, ¬ StableExtension G S := by
  refine ⟨selfAttack, ⟨admissible_empty _, fun T hT _ x hx => ?_⟩, fun S hS => ?_⟩
  · exact (hT.1 x hx ⟨x, hx, trivial⟩).elim
  · by_cases h : () ∈ S
    · exact hS.1 () h ⟨(), h, trivial⟩
    · obtain ⟨y, hy, -⟩ := hS.2 () h
      exact h hy

/-! ### The Nixon diamond -/

-- Two arguments that attack each other.
private def nixonDiamond : Digraph Bool := ⟨(· ≠ ·)⟩

-- A set of booleans is determined by its two memberships.
private theorem set_bool_cases (S : Set Bool) :
    S = ∅ ∨ S = {true} ∨ S = {false} ∨ S = Set.univ := by
  by_cases ht : true ∈ S <;> by_cases hf : false ∈ S <;> simp [Set.ext_iff, ht, hf]

-- The stable extensions of the Nixon diamond are the two singletons.
private theorem stableExtension_nixonDiamond (S : Set Bool) :
    StableExtension nixonDiamond S ↔ S = {true} ∨ S = {false} := by
  rcases set_bool_cases S with rfl | rfl | rfl | rfl <;>
    simp [stableExtension_iff, Set.ext_iff, Attacks, nixonDiamond]

/-- **In the Nixon diamond, two arguments that attack each other, the preferred extensions and the
stable extensions are the two singletons.**

Source: P. M. Dung, *On the acceptability of arguments and its fundamental role in nonmonotonic
reasoning, logic programming and n-person games*, Artificial Intelligence 77 (1995), Section 2.1,
in substance. Derived here: this example. -/
theorem nixonDiamond_extensions :
    ∃ G : Digraph Bool, (∀ a b, G.Adj a b ↔ a ≠ b) ∧
      ∀ S, (PreferredExtension G S ↔ S = {true} ∨ S = {false}) ∧
        (StableExtension G S ↔ S = {true} ∨ S = {false}) := by
  refine ⟨nixonDiamond, fun a b => Iff.rfl, fun S => ⟨⟨fun h => ?_, fun h =>
    ((stableExtension_nixonDiamond S).2 h).preferredExtension⟩, stableExtension_nixonDiamond S⟩⟩
  rcases set_bool_cases S with rfl | hS | hS | rfl
  · have htrue := ((stableExtension_nixonDiamond {true}).2 (Or.inl rfl)).preferredExtension.1
    exact (h.2 htrue (Set.empty_subset _) rfl).elim
  · exact Or.inl hS
  · exact Or.inr hS
  · exact (h.1.1 true trivial ⟨false, trivial, Bool.false_ne_true⟩).elim

end Cslib.Planning.Argumentation
