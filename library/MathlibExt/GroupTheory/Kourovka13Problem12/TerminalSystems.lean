/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.SystemBound
import MathlibExt.GroupTheory.HyperbolicGroupExamples

/-!
# Comparing the terminal systems of splittings
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open SimpleGraph MulAction CerednikDrinfeld.Mumford
open scoped Pointwise

universe u

variable {G : Type u} [Group G]

namespace SplittingSystem

variable (S : SplittingSystem G)

attribute [local instance] normalConj

/- Translating a point and a side together preserves incidence. -/
theorem smul_view_iff (g : G) (x : S.Point) (a : S.sides) :
    g • a ∈ (g • x).view ↔ a ∈ x.view := by
  change g • a ∈ (fun b : S.sides => g • b) '' x.view ↔ _
  constructor
  · rintro ⟨b, hb, he⟩
    exact (MulAction.injective g he : b = a) ▸ hb
  exact fun h => ⟨a, h, rfl⟩

/- In a discrete system, only finitely many oriented sides distinguish any two points. -/
theorem finite_view_difference (hd : S.Discrete) (x y : S.Point) :
    {a : S.sides | ¬ (a ∈ x.view ↔ a ∈ y.view)}.Finite := by
  have h := (reachable_iff_reflTransGen _ _).mp ((S.isTree hd).connected x y)
  induction h with
  | refl => simp
  | @tail y z _ hyz ih =>
    obtain ⟨d, h⟩ := hyz
    apply (ih.insert d).subset
    intro a ha
    by_cases he : a = d
    · exact Or.inl he
    have hn : a ∈ y.view ↔ a ∈ z.view := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [S.tip_view, he]
    exact Or.inr (fun hx => ha (hx.trans hn))

/- An infinite subgroup fixes at most one point of a discrete system with finite
side stabilizers. -/
private theorem fixed_unique (hd : S.Discrete) (hp : S.Proper) (K : Subgroup G) [Infinite K]
    {x y : S.Point} (hx : K ≤ stabilizer G x) (hy : K ≤ stabilizer G y) : x = y := by
  apply Point.ext
  ext a
  by_contra h
  have hfin := S.finite_side_stab hp
  have he : (K : Set G).Finite := by
    apply (finite_smul_mem (G := G) a (S.finite_view_difference hd x y)).subset
    intro g hg
    change ¬ (g • a ∈ x.view ↔ g • a ∈ y.view)
    have h₁ := S.smul_view_iff g x a
    have h₂ := S.smul_view_iff g y a
    rw [mem_stabilizer_iff.mp (hx hg)] at h₁
    rw [mem_stabilizer_iff.mp (hy hg)] at h₂
    exact fun e => h (h₁.symm.trans (e.trans h₂))
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite K)) he.to_subtype

/- Each infinite vertex stabilizer is unsplittable over finite groups. -/
def Terminal : Prop := ∀ x : S.Point, Infinite (stabilizer G x) →
  ¬ SplitsOverFinite (stabilizer G x)

/- A subgroup which does not split over finite groups fixes a point of every
discrete system with finite side stabilizers. -/
private theorem fixed_of_not_splits (hd : S.Discrete) (hp : S.Proper) (K : Subgroup G)
    (hk : ¬ SplitsOverFinite K) : ∃ x : S.Point, K ≤ stabilizer G x := by
  by_contra h
  apply hk
  refine ⟨S.Point, inferInstance, S.graph, inferInstance, S.isTree hd, ?_, ?_, ?_⟩
  · intro x
    by_contra! hx
    exact h ⟨x, fun g hg => mem_stabilizer_iff.mpr (hx ⟨g, hg⟩)⟩
  · exact fun x y h g => S.noInversions x y h g.val
  intro x y hxy
  have := S.edge_finite hp x y hxy
  exact Finite.of_injective
    (fun g : (stabilizer K x ⊓ stabilizer K y : Subgroup K) =>
      (⟨g.val.val, g.property.1, g.property.2⟩ : (stabilizer G x ⊓ stabilizer G y : Subgroup G)))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg
      (fun z : (stabilizer G x ⊓ stabilizer G y : Subgroup G) => z.val) h)))

/- For two terminal discrete systems with finite side stabilizers of the same group, the infinite
vertex stabilizers of the first one occur as vertex stabilizers of the second one. -/
private theorem same_infinite_stabilizers (R : SplittingSystem G) (hd : S.Discrete) (hp : S.Proper)
    (hs : S.Terminal) (hd' : R.Discrete) (hp' : R.Proper) (hr : R.Terminal)
    (x : S.Point) [hx : Infinite (stabilizer G x)] :
    ∃ y : R.Point, stabilizer G x = stabilizer G y := by
  obtain ⟨y, hy⟩ := R.fixed_of_not_splits hd' hp' _ (hs x hx)
  have : Infinite (stabilizer G y) :=
    Infinite.of_injective (Subgroup.inclusion hy) (Subgroup.inclusion_injective hy)
  obtain ⟨z, hz⟩ := S.fixed_of_not_splits hd hp _ (hr y this)
  obtain rfl := S.fixed_unique hd hp _ le_rfl (hy.trans hz)
  exact ⟨y, le_antisymm hy hz⟩

/- For discrete systems with finite side stabilizers, the vertex groups are hyperbolic
if the ambient group is hyperbolic. -/
theorem vertex_hyperbolic (hG : Group.IsHyperbolic G) (hd : S.Discrete) (hp : S.Proper)
    (x : S.Point) : Group.IsHyperbolic (stabilizer G x) := by
  refine hyperbolic_vertex_stabilizer hG (S.isTree hd) ?_ x
  intro a b h
  have := S.edge_finite hp a b h
  infer_instance

/- If a hyperbolic group has a terminal discrete system with finite side stabilizers, the vertex
stabilizers of all such systems have a finite list of representatives up to conjugation. -/
private theorem terminal_groups (hG : Group.IsHyperbolic G) (hd : S.Discrete) (hp : S.Proper)
    (hs : S.Terminal) : ∃ L : Set (Subgroup G), L.Finite ∧ (∀ H ∈ L, Group.IsHyperbolic H) ∧
      ∀ R : SplittingSystem G, R.Discrete → R.Proper → R.Terminal →
        ∀ x : R.Point, ∃ g : G, stabilizer G (g • x) ∈ L := by
  obtain ⟨F, hf, hfin, hconj⟩ := finite_subgroup_representatives hG
  let f (i : orbitRel.Quotient G S.Point) := stabilizer G i.out
  refine ⟨F ∪ Set.range f, hf.union (Set.finite_range _), ?_, ?_⟩
  · rintro K (hk | ⟨i, rfl⟩)
    · have := hfin K hk
      exact Group.IsHyperbolic.of_finite K
    exact S.vertex_hyperbolic hG hd hp i.out
  intro R hd' hp' hr x
  rcases finite_or_infinite (stabilizer G x) with h | h
  · obtain ⟨g, hg⟩ := hconj _ h
    refine ⟨g, Or.inl ?_⟩
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact hg
  obtain ⟨y, hy⟩ := R.same_infinite_stabilizers S hd' hp' hr hd hp hs x
  let i := Quotient.mk (orbitRel G S.Point) y
  obtain ⟨g, hg⟩ : ∃ g : G, g • y = i.out := Quotient.exact (Quotient.out_eq i)
  refine ⟨g, Or.inr ⟨i, ?_⟩⟩
  unfold f
  rw [← hg, stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj, hy]

/- Let all systems of a hyperbolic group be discrete with finite side stabilizers and recovered
sides, and let the maximal ones be terminal. If a weighted tree bound holds, a single finite set of
splittings contains a translate of every compatible system. -/
theorem finite_models_of_terminal (hG : Group.IsHyperbolic G) {n : ℕ} (ht : TreeWeightBound G n)
    (hg : ∀ S : SplittingSystem G, S.Discrete ∧ S.Proper ∧ S.Recovers)
    (hm : ∀ S : SplittingSystem G, S.IsMaximal → S.Terminal) :
    ∃ U : Set (FinSplitting G), U.Finite ∧ ∀ S : SplittingSystem G,
      ∃ p : Outer G, ∀ s ∈ S.cells, p • s ∈ U := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ K : Subgroup G, Finite K → Nat.card K ≤ M := by
    obtain ⟨ι, hι, P, δ, hδ⟩ := hG
    obtain ⟨c, hc⟩ : ∃ c : ℕ, 2 * δ ≤ c := exists_nat_ge _
    exact ⟨_, fun K hK => finite_subgroup_bound P hδ hc K⟩
  let N := 6 * n * M
  have hb (R : SplittingSystem G) : Nat.card (orbitRel.Quotient G R.sides) ≤ N :=
    R.side_orbit_bound (hg R).1 (hg R).2.1 (hg R).2.2 ht hM
  have he (R : SplittingSystem G) := R.exists_maximal (fun T => T.cells_bound.trans (hb T))
  cases isEmpty_or_nonempty (SplittingSystem G) with
  | inl h => exact ⟨∅, Set.finite_empty, fun R => isEmptyElim R⟩
  | inr h =>
    obtain ⟨R, -, hr⟩ := he h.some
    obtain ⟨L, hf, hV, hL⟩ := R.terminal_groups hG (hg R).1 (hg R).2.1 (hm R hr)
    have ha (T : SplittingSystem G) (h : T.IsMaximal) := hL T (hg T).1 (hg T).2.1 (hm T h)
    obtain ⟨U, hu, h⟩ := finite_models {T : SplittingSystem G | T.IsMaximal} (2 * N) L hf hV
      (fun T h => ⟨(hg T).1, (hg T).2.1, (hg T).2.2,
        T.point_orbit_bound.trans (Nat.mul_le_mul_left _ (hb T)),
        (hb T).trans (by omega), ha T h⟩)
    refine ⟨U, hu, fun T => ?_⟩
    obtain ⟨Y, hy, hy'⟩ := he T
    obtain ⟨p, hp⟩ := h Y hy'
    exact ⟨p, fun s hs => hp s (hy hs)⟩

/- A finite family covering compatible systems also covers ordered compatible triples,
including repeated entries. -/
theorem triples_of_finite_models (h : ∃ U : Set (FinSplitting G), U.Finite ∧
    ∀ S : SplittingSystem G, ∃ p : Outer G, ∀ s ∈ S.cells, p • s ∈ U) :
    ∃ U : Set (FinSplitting G), U.Finite ∧ ∀ x y z : FinSplitting G, x.Compat y →
      y.Compat z → x.Compat z → ∃ p : Outer G, p • x ∈ U ∧ p • y ∈ U ∧ p • z ∈ U := by
  obtain ⟨U, hu, h⟩ := h
  refine ⟨U, hu, fun x y z hxy hyz hxz => ?_⟩
  have hp : ({x, y, z} : Set (FinSplitting G)).Pairwise FinSplitting.Compat := by
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hn <;>
      first | exact (hn rfl).elim | assumption | apply FinSplitting.Compat.symm; assumption
  let T : SplittingSystem G := ⟨{x, y, z}, by simp, ⟨x, by simp⟩, hp⟩
  obtain ⟨p, hp'⟩ := h T
  exact ⟨p, hp' x (by simp [T]), hp' y (by simp [T]), hp' z (by simp [T])⟩

end SplittingSystem

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
