/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.TreeOfBlobs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.EquivFin
import Domains.Biology.Phylogenetics.NetworkSize
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # General phylogenetic networks with a fixed number of reticulations -/

@[expose] public section

namespace WantedExt.Biology.GeneralPhylogeneticNetworkCountWanted

open Domains.Biology.Phylogenetics.TreeOfBlobs

/-- Edge multiplicities on distinctly labelled vertices; binary degrees bound them by two. -/
abbrev NetworkMatrix (n : ℕ) := Fin n → Fin n → Fin 3

/-- Realization by a general rooted binary network with `k` reticulations and the specified
leaf labels. Edges are indexed by `Fin (n + k - 1)`, the edge count of every such network, which
this declaration does not prove. Edge names are auxiliary. -/
def Realizes (k n ℓ : ℕ) (M : NetworkMatrix n) (label : Fin ℓ → Fin n) : Prop :=
  ∃ N : RootedBinaryNetwork (Fin ℓ) (Fin n) (Fin (n + k - 1)),
    N.leaf = label ∧ Nat.card {v // Nat.card {e // N.tgt e = v} = 2} = k ∧
      ∀ u v, Nat.card {e // N.src e = u ∧ N.tgt e = v} = (M u v).val

/-- The number of edge-multiplicity matrices on `n` distinctly labelled vertices that a general
rooted binary network with `k` reticulations realizes and that satisfy `P`. -/
noncomputable def vertexCount (k n : ℕ) (P : NetworkMatrix n → Prop) : ℕ :=
  Nat.card {M : NetworkMatrix n // (∃ ℓ label, Realizes k n ℓ M label) ∧ P M}

/-- Pairs of an edge-multiplicity matrix on `2ℓ + 2k - 1` labelled vertices and an assignment of
the `ℓ` leaf labels to vertices, realized by a general rooted binary network with `k`
reticulations, whose matrix satisfies `P`. Vertices are indexed by `Fin (2 * ℓ + 2 * k - 1)`, the
vertex count of every such network, which this declaration does not prove. -/
abbrev LeafModels (k ℓ : ℕ) (P : NetworkMatrix (2 * ℓ + 2 * k - 1) → Prop) :=
  {p : NetworkMatrix (2 * ℓ + 2 * k - 1) × (Fin ℓ → Fin (2 * ℓ + 2 * k - 1)) //
    Realizes k (2 * ℓ + 2 * k - 1) ℓ p.1 p.2 ∧ P p.1}

/-- Isomorphism preserves every leaf label and all edge multiplicities. -/
def leafIso {k ℓ : ℕ} {P : NetworkMatrix (2 * ℓ + 2 * k - 1) → Prop}
    (a b : LeafModels k ℓ P) : Prop :=
  ∃ σ : Equiv.Perm (Fin (2 * ℓ + 2 * k - 1)),
    (∀ u v, b.val.1 (σ u) (σ v) = a.val.1 u v) ∧
      ∀ x, σ (a.val.2 x) = b.val.2 x

/-- The number of general rooted binary networks with `ℓ` labelled leaves and `k` reticulations
satisfying `P`, counted up to renaming of the unlabelled vertices with each leaf label fixed. -/
noncomputable def leafCount (k ℓ : ℕ)
    (P : NetworkMatrix (2 * ℓ + 2 * k - 1) → Prop) : ℕ :=
  Nat.card (Quot (leafIso (k := k) (ℓ := ℓ) (P := P)))

/-- Every non-leaf vertex has a child of indegree one. -/
def TreeChild {n : ℕ} (M : NetworkMatrix n) : Prop :=
  ∀ v, (∃ w, M v w ≠ 0) →
    ∃ w, M v w ≠ 0 ∧ (∑ u : Fin n, (M u w).val) = 1

/-- Two edges have the same ordered pair of endpoints. -/
def HasParallelEdges {n : ℕ} (M : NetworkMatrix n) : Prop :=
  ∃ u v, (M u v).val = 2

/-- Networks violating the tree-child condition or containing parallel edges. -/
def Exceptional {n : ℕ} (M : NetworkMatrix n) : Prop :=
  ¬ TreeChild M ∨ HasParallelEdges M

/-- `d (1 - (-1)^n) (√2/e)^n n^(n+2k-1)`. -/
noncomputable def vertexScale (k : ℕ) (d : ℝ) (n : ℕ) : ℝ :=
  d * (1 - (-1 : ℝ) ^ n) * (Real.sqrt 2 / Real.exp 1) ^ n *
    (n : ℝ) ^ (n + 2 * k - 1)

/-- `2^(3k-1) d (2/e)^ℓ ℓ^(ℓ+2k-1)`. -/
noncomputable def leafScale (k : ℕ) (d : ℝ) (ℓ : ℕ) : ℝ :=
  (2 : ℝ) ^ (3 * k - 1) * d * (2 / Real.exp 1) ^ ℓ *
    (ℓ : ℝ) ^ (ℓ + 2 * k - 1)

end WantedExt.Biology.GeneralPhylogeneticNetworkCountWanted

namespace Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics

open WantedExt.Biology.GeneralPhylogeneticNetworkCountWanted TreeOfBlobs Relation Finset Function

variable {n k ℓ : ℕ} {M : NetworkMatrix n}

/-- Total multiplicity of arcs out of `v`. -/
def row (M : NetworkMatrix n) (v : Fin n) := ∑ w, (M v w).val

/-- Total multiplicity of arcs into `v`. -/
def col (M : NetworkMatrix n) (v : Fin n) := ∑ w, (M w v).val

/-- Vertices of indegree two. -/
abbrev Heads (M : NetworkMatrix n) := {v // col M v = 2}

/-- Vertices of outdegree zero. -/
abbrev Sinks (M : NetworkMatrix n) := {v // row M v = 0}

/-- Acyclic matrices with one root, the four binary degree pairs, and `k` reticulations. -/
structure Valid (k : ℕ) (M : NetworkMatrix n) : Prop where
  /-- No positive entries form a directed cycle. -/
  acyclic : ∀ v, ¬ TransGen (fun a b => M a b ≠ 0) v v
  /-- A unique column has sum zero. -/
  root : ∃! v, col M v = 0
  /-- The row and column sums at each vertex give one of the four vertex types. -/
  shape : ∀ v, (col M v = 0 ∧ row M v = 2) ∨ (col M v = 1 ∧ row M v = 0) ∨
    (col M v = 1 ∧ row M v = 2) ∨ (col M v = 2 ∧ row M v = 1)
  /-- Exactly `k` columns have sum two. -/
  heads : Nat.card (Heads M) = k

/-- A leaf labelling injects the labels onto the zero rows. -/
def Labels (M : NetworkMatrix n) (l : Fin ℓ → Fin n) : Prop :=
  Injective l ∧ ∀ v, v ∈ Set.range l ↔ row M v = 0

/-- The sum of column sums counts one arc per nonroot and an extra one per reticulation. -/
theorem Valid.total (h : Valid k M) : (∑ v, col M v) + 1 = n + k := by
  have hc (v : Fin n) : col M v + (if col M v = 0 then 1 else 0) =
      1 + (if col M v = 2 then 1 else 0) := by
    have := h.shape v
    split_ifs <;> omega
  have hs := sum_congr (s₁ := univ) rfl fun v _ => hc v
  obtain ⟨r, hr, hu⟩ := h.root
  have hzero : univ.filter (fun v => col M v = 0) = {r} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨hu v, fun e => e ▸ hr⟩
  have hk := h.heads
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hk
  simpa only [sum_add_distrib, sum_boole, Nat.cast_id, hzero, card_singleton, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hk] using hs

private theorem edge_sums {E : Type} [Finite E] (s t : E → Fin n)
    (he : ∀ u v, Nat.card {e // s e = u ∧ t e = v} = (M u v).val) :
    (∀ u, Nat.card {e // s e = u} = row M u) ∧ (∀ v, Nat.card {e // t e = v} = col M v) ∧
      (fun a b => ∃ e, s e = a ∧ t e = b) = (fun a b => M a b ≠ 0) := by
  have partition (f g : E → Fin n) (v : Fin n) :
      Nat.card {e // f e = v} = ∑ w, Nat.card {e // f e = v ∧ g e = w} := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun e : {e // f e = v} => g e.val)),
      Nat.card_sigma]
    exact sum_congr rfl fun w _ => Nat.card_congr
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun e => f e = v) (fun e => g e = w))
  refine ⟨fun u => ?_, fun v => ?_, funext fun a => funext fun b => propext ?_⟩
  · rw [partition s t u]
    exact sum_congr rfl fun v _ => he u v
  · rw [partition t s v]
    exact sum_congr rfl fun u _ => (Nat.card_congr
      (Equiv.subtypeEquivRight fun _ => and_comm)).trans (he u v)
  · rw [← Fin.val_ne_zero_iff, ← he, ← Nat.pos_iff_ne_zero, Nat.card_pos_iff]
    exact ⟨fun ⟨e, h⟩ => ⟨⟨⟨e, h⟩⟩, inferInstance⟩, fun ⟨⟨e⟩, _⟩ => ⟨e.val, e.property⟩⟩

private theorem edges (h : Valid k M) :
    ∃ s t : Fin (n + k - 1) → Fin n, ∀ u v, Nat.card {e // s e = u ∧ t e = v} = (M u v).val := by
  let E := Σ u : Fin n, Σ v : Fin n, Fin (M u v).val
  have hE : Fintype.card E = n + k - 1 := by
    simp only [E, Fintype.card_sigma, Fintype.card_fin]
    rw [sum_comm]
    exact Nat.eq_sub_of_add_eq h.total
  let e := (Fintype.equivFinOfCardEq hE).symm
  refine ⟨fun i => (e i).1, fun i => (e i).2.1, fun u v => ?_⟩
  let f : Fin (M u v).val → {i // (e i).1 = u ∧ (e i).2.1 = v} :=
    fun j => ⟨e.symm ⟨u, v, j⟩, by rw [e.apply_symm_apply]; exact ⟨rfl, rfl⟩⟩
  have hf : Bijective f := by
    constructor
    · intro i j he
      have he' : (⟨u, v, i⟩ : E) = ⟨u, v, j⟩ := e.symm.injective (congrArg Subtype.val he)
      exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj he').2)).2
    · rintro ⟨i, hi⟩
      obtain ⟨⟨a, b, j⟩, rfl⟩ := e.symm.surjective i
      rw [e.apply_symm_apply] at hi
      change a = u ∧ b = v at hi
      obtain ⟨rfl, rfl⟩ := hi
      exact ⟨j, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf).symm).trans (Nat.card_fin _)

/-- Realizing a matrix with a particular label map is equivalent to validity and a bijection
of the labels onto its sinks. -/
theorem realizes_iff {l : Fin ℓ → Fin n} : Realizes k n ℓ M l ↔ Valid k M ∧ Labels M l := by
  constructor
  · rintro ⟨N, rfl, hk, he⟩
    obtain ⟨hs, ht, ha⟩ := edge_sums N.src N.tgt he
    have hc := N.acyclic
    rw [ha] at hc
    have hr := N.indeg_root
    rw [ht] at hr
    have ho := N.outdeg_root
    rw [hs] at ho
    have hd := N.degree_cases
    simp_rw [ht, hs] at hd
    simp_rw [ht] at hk
    refine ⟨⟨hc, ⟨N.root, hr, ?_⟩, ?_, hk⟩, N.leaf_injective, ?_⟩
    · intro v hv
      by_contra h
      have := hd v h
      omega
    · intro v
      by_cases h : v = N.root
      · exact .inl (h ▸ And.intro hr ho)
      exact .inr (hd v h)
    · intro v
      rw [N.mem_range_leaf, ht, hs]
      by_cases h : v = N.root
      · subst v
        omega
      have := hd v h
      omega
  · rintro ⟨h, hi, hl⟩
    obtain ⟨s, t, he⟩ := edges h
    obtain ⟨hs, ht, ha⟩ := edge_sums s t he
    obtain ⟨r, hr, hu⟩ := h.root
    have ho := h.shape r
    let N : RootedBinaryNetwork (Fin ℓ) (Fin n) (Fin (n + k - 1)) := {
      src := s, tgt := t, root := r, leaf := l, leaf_injective := hi
      mem_range_leaf := fun v => by rw [hl, ht, hs]; have := h.shape v; omega
      indeg_root := (ht r).trans hr
      outdeg_root := (hs r).trans (by omega)
      degree_cases := fun v hv => by
        rw [ht, hs]
        exact (h.shape v).resolve_left fun e => hv (hu v e.1)
      acyclic := by rw [ha]; exact h.acyclic }
    refine ⟨N, rfl, ?_, he⟩
    change Nat.card {v // Nat.card {e // t e = v} = 2} = k
    simp_rw [ht]
    exact h.heads

private theorem labelled (h : Valid k M) :
    ∃ l, Realizes k n (Nat.card (Sinks M)) M l := by
  rw [Nat.card_eq_fintype_card]
  let e := (Fintype.equivFin (Sinks M)).symm
  refine ⟨fun i => (e i).val, realizes_iff.mpr ⟨h, Subtype.val_injective.comp e.injective, ?_⟩⟩
  intro v
  constructor
  · rintro ⟨i, rfl⟩
    exact (e i).property
  · intro hv
    exact ⟨e.symm ⟨v, hv⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩

/-- For a valid matrix, `n + 1` is twice the sum of the sink and reticulation counts,
by `RootedBinaryNetwork.card_vertices_and_edges` applied to a realization. -/
theorem Valid.size (h : Valid k M) : n + 1 = 2 * Nat.card (Sinks M) + 2 * k := by
  obtain ⟨_, N, -, hk, -⟩ := labelled h
  simpa only [Nat.card_fin] using (N.card_vertices_and_edges hk).1

/-- Matrices of valid networks in the specified subclass. -/
abbrev Matrices (k n : ℕ) (P : NetworkMatrix n → Prop) := {M // Valid k M ∧ P M}

/-- Forgetting the leaf labels in the realization test leaves precisely the valid matrices. -/
theorem vertex_eq (k n : ℕ) (P : NetworkMatrix n → Prop) :
    vertexCount k n P = Nat.card (Matrices k n P) := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun M => and_congr_left' ?_)
  constructor
  · rintro ⟨ℓ, l, h⟩
    exact (realizes_iff.mp h).1
  · exact fun h => ⟨_, labelled h⟩

end Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics
