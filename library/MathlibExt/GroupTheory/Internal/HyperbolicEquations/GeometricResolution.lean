/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.ActionSkeleton
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.SublinearShortening
public import MathlibExt.GroupTheory.TreeAction.FiniteEdges

/-!
# Resolving a limit action relative to universally elliptic subgroups
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction
open MathlibExt.GroupTheory.TreeAction.Internal

universe u v

open Set Metric Filter MulAction

namespace MathlibExt.GroupTheory.Shortening.Internal

open StableKernel.Internal BestvinaPaulin.Internal Metric.TreeAction.Internal

variable {G : Type v} [Group G] {T : Type u} [MetricSpace T] [MulAction G T]

-- A nonempty real tree with the stated bounds on stabilizers.
def Tame (G : Type v) [Group G] (T : Type u) [MetricSpace T] [MulAction G T] : Prop :=
  Nonempty T ∧ IsRealTree T ∧ ∃ N M : ℕ, Control G T N M

-- A simplicial decomposition with controlled edge and vertex actions.
def Skeleton (G : Type v) [Group G] (T : Type u) [MetricSpace T] [MulAction G T] : Prop :=
  ∃ (X : Type v) (_ : Countable X) (_ : MulAction G X) (A : SimpleGraph X),
    A.IsTree ∧ (∀ g : G, ∀ x y, A.Adj x y → A.Adj (g • x) (g • y)) ∧
      (∀ g : G, ∀ x y, A.Adj x y → g • x = y → g • y ≠ x) ∧
      edgeStabilizers G A ⊆ Elliptic G T ∧ Elliptic G T ⊆ Elliptic G X ∧
      ∀ x : X, BasicAction (stabilizer G x) T

variable [IsIsometricSMul G T]

private theorem Tame.fixed_torsion (h : Tame G T) {g : G} (hg : IsOfFinOrder g) :
    ∃ t : T, g • t = t := by
  have : Nonempty T := h.1
  by_contra! hn
  obtain ⟨d, hd, ⟨x, hx⟩, -⟩ := h.2.1.exists_translationLength hn
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  have he' := hx n
  rw [he, one_smul, dist_self] at he'
  exact (mul_pos (by exact_mod_cast hn) hd).ne he'

-- Finite subgroups fix a point in a tame action.
theorem Tame.fixed_finite (h : Tame G T) {A : Subgroup G} [Finite A] : A ∈ Elliptic G T := by
  obtain ⟨t, ht⟩ := h.2.1.2.exists_forall_fixed h.2.1.1 (fun x : A => (x : G))
    (fun x => h.fixed_torsion (by
      obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite x)
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, congrArg (fun a : A => (a : G)) he⟩))
    (fun x y => h.fixed_torsion (by
      obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (x * y))
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, congrArg (fun a : A => (a : G)) he⟩))
  exact ⟨t, fun x hx => ht ⟨x, hx⟩⟩

omit [IsIsometricSMul G T] in
-- Tameness passes to the restricted action of a subgroup.
theorem Tame.subgroup (h : Tame G T) (B : Subgroup G) : Tame B T := by
  obtain ⟨ht, h₀, N, M, hc⟩ := h
  exact ⟨ht, h₀, N, M, control_subgroup hc B⟩

omit [IsIsometricSMul G T] [MetricSpace T] in
-- Add edge stabilizers and their conjugates to the family of marks.
theorem mark_edges [Countable G] {X : Type v} [Countable X] [MulAction G X]
    (A : SimpleGraph X) {H : Set (Subgroup G)} (hc : H.Countable) (he : H ⊆ Elliptic G X)
    (ht : H ⊆ Elliptic G T) (ha : edgeStabilizers G A ⊆ Elliptic G T) :
    ∃ M : Set (Subgroup G), M.Countable ∧ H ⊆ M ∧ M ⊆ Elliptic G T ∧ M ⊆ Elliptic G X ∧
      (∀ L ∈ M, ∀ g : G, L.map (MulAut.conj g).toMonoidHom ∈ M) ∧ edgeStabilizers G A ⊆ M := by
  let M := Conjugates (H ∪ edgeStabilizers G A)
  exact ⟨M, conjugates_countable (hc.union (edgeGroups_countable A)),
    Set.subset_union_left.trans (subset_conjugates _), conjugates_elliptic (Set.union_subset ht ha),
    conjugates_elliptic (Set.union_subset he (edgeGroups_elliptic A)),
    fun _ h => conjugates_closed h,
    Set.subset_union_right.trans (subset_conjugates _)⟩

-- A splitting into terminal vertex groups respecting the given family.
def Pieces (G : Type v) [Group G] (H : Set (Subgroup G)) : Prop :=
  ∃ (X : Type v) (_ : MulAction G X) (A : SimpleGraph X), IsFiniteEdgeSplitting G X A ∧
    H ⊆ Elliptic G X ∧ ∀ x : X, Group.FG (stabilizer G x) ∧ IsTerminal (stabilizer G x)

-- The two levels of a decomposition relative to marked subgroups.
def Decomposed (G : Type v) [Group G] (T : Type u) [MetricSpace T] [MulAction G T]
    (H : Set (Subgroup G)) : Prop :=
  H.Countable ∧ H ⊆ Elliptic G T ∧ ∃ (X : Type v) (_ : MulAction G X) (A : SimpleGraph X),
    IsFiniteEdgeSplitting G X A ∧ H ⊆ Elliptic G X ∧ ∀ x : X, Skeleton (stabilizer G x) T

omit [IsIsometricSMul G T] in
-- Skeletons on the terminal pieces give a decomposition.
theorem decomposed_of_pieces
    (hR : ∀ (V : Type v) [Group V] [Group.FG V] [MulAction V T] [IsIsometricSMul V T],
      IsTerminal V → Tame V T → Skeleton V T)
    [IsIsometricSMul G T] {H : Set (Subgroup G)} (hc : H.Countable) (he : H ⊆ Elliptic G T)
    (hT : Tame G T) (h : Pieces G H) : Decomposed G T H := by
  obtain ⟨X, hX, A, hA, hfix, hp⟩ := h
  refine ⟨hc, he, X, hX, A, hA, hfix, fun x => ?_⟩
  have := (hp x).1
  have : IsIsometricSMul (stabilizer G x) T :=
    ⟨fun g => Isometry.of_dist_eq fun a b => dist_smul (g : G) a b⟩
  exact hR _ (hp x).2 (hT.subgroup _)

end MathlibExt.GroupTheory.Shortening.Internal
