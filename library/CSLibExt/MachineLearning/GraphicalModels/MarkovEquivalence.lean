/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.BayesianDirichletScore

/-!
# Markov-equivalent DAGs are connected by covered-edge reversals

A structure is a parent-set map `Pa : V → Finset V` on a finite type (edge `u → v` iff
`u ∈ Pa v`), the representation of `CoveredReversal` and the BDe score in
`CSLibExt/MachineLearning/GraphicalModels/BayesianDirichletScore.lean`. By Verma and Pearl, two
DAGs are Markov equivalent iff they have the same skeleton and the same v-structures.

## Main definitions

* `IsAcyclic Pa`: the structure has no directed cycle.
* `Adjacent Pa u w`, `IsVStructure Pa u w z`: the skeleton and the v-structures.

## Main results

* `reflTransGen_coveredReversal_of_markovEquivalent`: **Chickering's transformational
  characterization** (Chickering 1995, Theorem 2): two acyclic structures with the same skeleton
  and the same v-structures are connected by a sequence of covered-edge reversals.
* `bdeScore_eq_of_markovEquivalent`: with `bdeScore_eq_of_reflTransGen`, such structures have
  the same BDe score (score equivalence; Heckerman, Geiger and Chickering 1995).

## Proof

Strong induction on the number of differently-oriented edges. A difference yields a covered edge
of `Pa` oriented differently in `Pa'` (Chickering's procedure Find-Edge, choosing extremal nodes
by ancestry); reversing it keeps the structure acyclic, preserves skeleton and
v-structures, and removes one difference.

## References

* T. Verma and J. Pearl, *Equivalence and synthesis of causal models*, Proc. 6th Conference on
  Uncertainty in Artificial Intelligence (1990).
* D. M. Chickering, *A transformational characterization of equivalent Bayesian network
  structures*, Proc. 11th Conference on Uncertainty in Artificial Intelligence (1995);
  arXiv:1302.4938.
* D. Heckerman, D. Geiger and D. M. Chickering, *Learning Bayesian networks: the combination
  of knowledge and statistical data*, Machine Learning 20 (1995), 197–243.
-/

@[expose] public section

namespace Cslib.MachineLearning.GraphicalModels.BayesianDirichlet

/-- The structure has no directed cycle. -/
def IsAcyclic {V : Type*} (Pa : V → Finset V) : Prop :=
  ∀ v, ¬Relation.TransGen (fun u w => u ∈ Pa w) v v

/-- `u` and `w` are adjacent (joined by an edge in either direction). -/
def Adjacent {V : Type*} (Pa : V → Finset V) (u w : V) : Prop := u ∈ Pa w ∨ w ∈ Pa u

/-- `u → w ← z` is a v-structure: two non-adjacent distinct parents of a common child. -/
def IsVStructure {V : Type*} (Pa : V → Finset V) (u w z : V) : Prop :=
  u ≠ z ∧ u ∈ Pa w ∧ z ∈ Pa w ∧ ¬Adjacent Pa u z

-- No self-parent in an acyclic structure.
theorem not_mem_self_of_acyclic {V : Type*} {Pa : V → Finset V}
    (h : IsAcyclic Pa) (x : V) : x ∉ Pa x :=
  fun hx => h x (Relation.TransGen.single hx)

-- No 2-cycle in an acyclic structure.
theorem cycle2_of_acyclic {V : Type*} {Pa : V → Finset V}
    (h : IsAcyclic Pa) {x y : V} (hxy : x ∈ Pa y) (hyx : y ∈ Pa x) : False :=
  h y (Relation.TransGen.tail (Relation.TransGen.single hyx) hxy)

-- No 3-cycle in an acyclic structure.
theorem cycle3_of_acyclic {V : Type*} {Pa : V → Finset V}
    (h : IsAcyclic Pa) {a b c : V} (hab : a ∈ Pa b) (hbc : b ∈ Pa c)
    (hca : c ∈ Pa a) : False :=
  h a (Relation.TransGen.tail
    (Relation.TransGen.tail (Relation.TransGen.single hab) hbc) hca)

/-- On finitely many vertices, a nonempty set has a member with no member strictly before it, for
ancestry in an acyclic structure. -/
private theorem exists_min_anc {V : Type*} [Finite V] {Pa : V → Finset V}
    (h : IsAcyclic Pa) (s : Set V) (hne : s.Nonempty) :
    ∃ y ∈ s, ∀ b ∈ s, ¬Relation.TransGen (fun u w => u ∈ Pa w) b y :=
  have : Std.Irrefl (Relation.TransGen fun u w => u ∈ Pa w) := ⟨h⟩
  (Finite.wellFounded_of_trans_of_irrefl _).has_min s hne

/-- On finitely many vertices, a nonempty set has a member with no member strictly after it, for
ancestry in an acyclic structure. -/
private theorem exists_max_anc {V : Type*} [Finite V] {Pa : V → Finset V}
    (h : IsAcyclic Pa) (s : Set V) (hne : s.Nonempty) :
    ∃ y ∈ s, ∀ a ∈ s, ¬Relation.TransGen (fun u w => u ∈ Pa w) y a :=
  have : Std.Irrefl (Function.swap (Relation.TransGen fun u w => u ∈ Pa w)) := ⟨h⟩
  (Finite.wellFounded_of_trans_of_irrefl
    (Function.swap (Relation.TransGen fun u w => u ∈ Pa w))).has_min s hne

-- A covered reversal only flips the edge `x → y` to `y → x`.
theorem mem_reversal {V : Type*} [DecidableEq V] {Pa : V → Finset V}
    {x y : V} (hxy : x ≠ y) (hxx : x ∉ Pa x) (hPay : Pa y = insert x (Pa x))
    (u v : V) :
    u ∈ Function.update (Function.update Pa y (Pa x)) x (insert y (Pa x)) v ↔
      ((u = y ∧ v = x) ∨ (¬(u = x ∧ v = y) ∧ u ∈ Pa v)) := by
  simp only [Function.update_apply]
  split_ifs <;> grind

-- A covered reversal preserves the skeleton.
theorem adjacent_reversal {V : Type*} [DecidableEq V] {Pa : V → Finset V}
    {x y : V} (hxy : x ≠ y) (hxx : x ∉ Pa x) (hPay : Pa y = insert x (Pa x))
    (u w : V) :
    Adjacent (Function.update (Function.update Pa y (Pa x)) x (insert y (Pa x))) u w ↔
      Adjacent Pa u w := by
  unfold Adjacent
  grind [mem_reversal hxy hxx hPay]

/-- A covered reversal preserves v-structures. -/
private theorem isVStructure_reversal {V : Type*} [DecidableEq V] {Pa : V → Finset V}
    {x y : V} (hxy : x ≠ y) (hxx : x ∉ Pa x) (hPay : Pa y = insert x (Pa x))
    (u w z : V) :
    IsVStructure (Function.update (Function.update Pa y (Pa x)) x (insert y (Pa x))) u w z ↔
      IsVStructure Pa u w z := by
  unfold IsVStructure
  simp only [adjacent_reversal hxy hxx hPay, mem_reversal hxy hxx hPay]
  unfold Adjacent
  grind

/-- A covered reversal of an acyclic structure is acyclic. -/
private theorem acyclic_reversal {V : Type*} [DecidableEq V] {Pa : V → Finset V}
    {x y : V} (h : IsAcyclic Pa) (hxy : x ≠ y) (hPay : Pa y = insert x (Pa x)) :
    IsAcyclic (Function.update (Function.update Pa y (Pa x)) x (insert y (Pa x))) := by
  have hmem := mem_reversal hxy (not_mem_self_of_acyclic h x) hPay
  set Pa₁ := Function.update (Function.update Pa y (Pa x)) x (insert y (Pa x)) with hPa₁
  -- a path that starts at `x` need not use the new edge `y → x`
  have hx {b : V} (hb : Relation.ReflTransGen (fun u w => u ∈ Pa₁ w) x b) :
      Relation.ReflTransGen (fun u w => u ∈ Pa w) x b := by
    induction hb with
    | refl => exact .refl
    | tail _ hs ih =>
      rcases (hmem _ _).1 hs with ⟨-, rfl⟩ | ⟨-, hs⟩
      exacts [.refl, ih.tail hs]
  have hnxy : ¬Relation.ReflTransGen (fun u w => u ∈ Pa₁ w) x y := fun hp => by
    rcases hp.cases_tail with rfl | ⟨b, hb, hby⟩
    · exact hxy rfl
    · rw [hPa₁, Function.update_of_ne hxy.symm, Function.update_self] at hby
      exact h x (Relation.TransGen.tail' (hx hb) hby)
  have hT {a b : V} (hab : Relation.TransGen (fun u w => u ∈ Pa₁ w) a b) :
      Relation.TransGen (fun u w => u ∈ Pa w) a b ∨
        (Relation.ReflTransGen (fun u w => u ∈ Pa₁ w) a y ∧
          Relation.ReflTransGen (fun u w => u ∈ Pa₁ w) x b) := by
    induction hab with
    | single hs =>
      rcases (hmem _ _).1 hs with ⟨rfl, rfl⟩ | ⟨-, hs⟩
      exacts [.inr ⟨.refl, .refl⟩, .inl (.single hs)]
    | tail hp hs ih =>
      rcases (hmem _ _).1 hs with ⟨rfl, rfl⟩ | ⟨-, hs'⟩
      · exact .inr ⟨hp.to_reflTransGen, .refl⟩
      · exact ih.imp (·.tail hs') fun ih => ⟨ih.1, ih.2.tail hs⟩
  intro v hv
  rcases hT hv with hc | ⟨hvy, hxv⟩
  exacts [h v hc, hnxy (hxv.trans hvy)]

end BayesianDirichlet

open BayesianDirichlet in
/-- A covered reversal of an acyclic structure is acyclic. -/
theorem IsAcyclic.coveredReversal {V : Type*} [DecidableEq V] {Pa Pa' : V → Finset V}
    (h : IsAcyclic Pa) (hc : CoveredReversal Pa Pa') : IsAcyclic Pa' := by
  obtain ⟨x, y, hxy, hPay, rfl⟩ := hc
  exact acyclic_reversal h hxy hPay

namespace BayesianDirichlet

/-- The ordered pairs where `Pa` and `Pa'` orient the shared edge differently. -/
private def diffEdges {V : Type*} [DecidableEq V] [Fintype V] (Pa Pa' : V → Finset V) :
    Finset (V × V) :=
  Finset.univ.filter (fun p : V × V => p.1 ∈ Pa p.2 ∧ p.2 ∈ Pa' p.1)

/-- No differently-oriented edges means the structures agree. -/
private theorem eq_of_diffEdges_empty {V : Type*} [DecidableEq V] [Fintype V]
    {Pa Pa' : V → Finset V}
    (hskel : ∀ u w, Adjacent Pa u w ↔ Adjacent Pa' u w)
    (hempty : diffEdges Pa Pa' = ∅) : Pa = Pa' := by
  funext v
  ext u
  have h1 := hskel u v
  have h2 := Finset.ext_iff.1 hempty (u, v)
  have h3 := Finset.ext_iff.1 hempty (v, u)
  unfold Adjacent at h1
  simp only [diffEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_and] at h2 h3
  tauto

/-- Reversing a differently-oriented covered edge strictly reduces the difference count. -/
private theorem card_diffEdges_lt_of_reversal {V : Type*} [DecidableEq V] [Fintype V]
    {Pa Pa' : V → Finset V} (h : IsAcyclic Pa) (h' : IsAcyclic Pa')
    {x y : V} (hxy : x ≠ y) (hxPy : x ∈ Pa y) (hyx : y ∈ Pa' x)
    (hPay : Pa y = insert x (Pa x)) :
    (diffEdges (Function.update (Function.update Pa y (Pa x)) x (insert y (Pa x)))
      Pa').card < (diffEdges Pa Pa').card := by
  have hmem := mem_reversal hxy (not_mem_self_of_acyclic h x) hPay
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨(x, y), ?_, ?_⟩)
  · rintro ⟨u, v⟩ hp
    simp only [diffEdges, Finset.mem_filter, Finset.mem_univ, true_and, hmem] at hp ⊢
    rcases hp with ⟨⟨rfl, rfl⟩ | ⟨-, huv⟩, hvu⟩
    exacts [(cycle2_of_acyclic h' hvu hyx).elim, ⟨huv, hvu⟩]
  · simp [diffEdges, hxPy, hyx]
  · simp [diffEdges, hmem, hxy]

/-- Chickering's edge selection: a difference yields a covered, differently-oriented edge. -/
private theorem exists_covered_of_diffEdges_nonempty {V : Type*} [DecidableEq V] [Fintype V]
    {Pa Pa' : V → Finset V} (h : IsAcyclic Pa) (h' : IsAcyclic Pa')
    (hskel : ∀ u w, Adjacent Pa u w ↔ Adjacent Pa' u w)
    (hv : ∀ u w z, IsVStructure Pa u w z ↔ IsVStructure Pa' u w z)
    (hne : (diffEdges Pa Pa').Nonempty) :
    ∃ x y, x ≠ y ∧ x ∈ Pa y ∧ y ∈ Pa' x ∧ Pa y = insert x (Pa x) := by
  obtain ⟨⟨a, b⟩, hab⟩ := hne
  simp only [diffEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hab
  obtain ⟨y, ⟨x₀, hx₀⟩, hymin⟩ := exists_min_anc h {c | ∃ a, a ∈ Pa c ∧ c ∈ Pa' a} ⟨b, a, hab⟩
  obtain ⟨x, ⟨hxPy, hyx⟩, hxmax⟩ := exists_max_anc h {c | c ∈ Pa y ∧ y ∈ Pa' c} ⟨x₀, hx₀⟩
  have hxy : x ≠ y := fun heq => not_mem_self_of_acyclic h x (heq ▸ hxPy)
  refine ⟨x, y, hxy, hxPy, hyx, ?_⟩
  ext z
  rw [Finset.mem_insert]
  constructor
  · intro hzy
    by_contra! hz
    by_cases hadj : Adjacent Pa z x
    · have hxz := hadj.resolve_left hz.2
      rcases (hskel x z).1 (.inl hxz) with hxz' | hzx'
      · rcases (hskel z y).1 (.inl hzy) with hzy' | hyz'
        · exact cycle3_of_acyclic h' hyx hxz' hzy'
        · exact hxmax z ⟨hzy, hyz'⟩ (.single hxz)
      · exact hymin z ⟨x, hxz, hzx'⟩ (.single hzy)
    · exact cycle2_of_acyclic h' ((hv z y x).1 ⟨hz.1, hzy, hxPy, hadj⟩).2.2.1 hyx
  · rintro (rfl | hw)
    · exact hxPy
    by_contra hnzy
    have hnadj : ¬Adjacent Pa y z := fun hadj =>
      hadj.elim (fun hyz => cycle3_of_acyclic h hw hxPy hyz) hnzy
    rcases (hskel z x).1 (.inl hw) with hzx' | hxw'
    · have hyz : y ≠ z := fun heq => cycle2_of_acyclic h hxPy (heq ▸ hw)
      exact cycle2_of_acyclic h hxPy
        ((hv y x z).2 ⟨hyz, hyx, hzx', fun hh => hnadj ((hskel y z).2 hh)⟩).2.1
    · exact hymin x ⟨z, hw, hxw'⟩ (.single hxPy)

/-- **Chickering's transformational characterization** (1995): two acyclic structures with the
same skeleton and the same v-structures (Markov equivalent by Verma and Pearl) are connected by
a sequence of covered-edge reversals. -/
theorem reflTransGen_coveredReversal_of_markovEquivalent {V : Type*} [DecidableEq V]
    [Finite V]
    {Pa Pa' : V → Finset V} (h : IsAcyclic Pa) (h' : IsAcyclic Pa')
    (hskel : ∀ u w, Adjacent Pa u w ↔ Adjacent Pa' u w)
    (hv : ∀ u w z, IsVStructure Pa u w z ↔ IsVStructure Pa' u w z) :
    Relation.ReflTransGen CoveredReversal Pa Pa' := by
  have _inst : Fintype V := Fintype.ofFinite V
  induction hn : (diffEdges Pa Pa').card using Nat.strong_induction_on generalizing Pa with
  | _ n ih =>
    subst hn
    rcases (diffEdges Pa Pa').eq_empty_or_nonempty with hempty | hne
    · rw [eq_of_diffEdges_empty hskel hempty]
    · obtain ⟨x, y, hxy, hxPy, hyx, hPay⟩ := exists_covered_of_diffEdges_nonempty h h' hskel hv hne
      have hxx := not_mem_self_of_acyclic h x
      exact .head ⟨x, y, hxy, hPay, rfl⟩
        (ih _ (card_diffEdges_lt_of_reversal h h' hxy hxPy hyx hPay) (acyclic_reversal h hxy hPay)
          (fun u w => (adjacent_reversal hxy hxx hPay u w).trans (hskel u w))
          (fun u w z => (isVStructure_reversal hxy hxx hPay u w z).trans (hv u w z)) rfl)

/-- **Score equivalence of BDe.** Let $V$ be a finite set of variables, each with a finite nonempty
set of values, let $p$ be a strictly positive real weight function on joint values, not necessarily
normalized, let $\alpha > 0$ be an equivalent sample size, and let $D$ be a list of complete
observations. If two acyclic parent-set structures on $V$ have the same skeleton and the same
v-structures, then they have the same BDe score, both scores computed with the same $p$, $\alpha$
and $D$: the Bayesian Dirichlet score of $D$ with hyperparameters $\alpha\, p(\cdot)$ marginalized
to each family. This is the score equivalence of Heckerman, Geiger and Chickering (1995). -/
theorem bdeScore_eq_of_markovEquivalent {V : Type*} [DecidableEq V] [Fintype V]
    {σ : V → Type*} [∀ v, Fintype (σ v)] [∀ v, DecidableEq (σ v)] [∀ v, Nonempty (σ v)]
    (p : ((v : V) → σ v) → ℝ) (hp : ∀ x, 0 < p x) {ess : ℝ} (hess : 0 < ess)
    (D : List ((v : V) → σ v)) {Pa Pa' : V → Finset V} (h : IsAcyclic Pa)
    (h' : IsAcyclic Pa') (hskel : ∀ u w, Adjacent Pa u w ↔ Adjacent Pa' u w)
    (hv : ∀ u w z, IsVStructure Pa u w z ↔ IsVStructure Pa' u w z) :
    bdeScore p ess D Pa' = bdeScore p ess D Pa := by
  have hrt := reflTransGen_coveredReversal_of_markovEquivalent h h' hskel hv
  exact bdeScore_eq_of_reflTransGen p hp hess D hrt

end Cslib.MachineLearning.GraphicalModels.BayesianDirichlet
