/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.SplittingLifts

/-!
# Recovering sides from the action on the subdivided tree
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.SplittingSystem

open SimpleGraph MulAction EndAlg
open scoped Pointwise

universe u

variable {G : Type u} [Group G] (S : SplittingSystem G)

attribute [local instance] normalConj

/- The subset corresponding to an oriented side, measured from the orbit of a point. -/
def traceSet (x : S.Point) (a : S.sides) : Set G := {g | a ∈ (g • x).view}

/- The original classes are recovered by reading off the sides of translates of a point. -/
def Recovers : Prop := ∀ (x : S.Point) (a : S.sides),
  ∃ h : AlmostInvariant (S.traceSet x a), EndAlg.mk _ h = a.val

/- If sides are recovered from the orbit of every point, there is no global fixed point. -/
theorem no_fixed (hr : S.Recovers) (x : S.Point) : ∃ g : G, g • x ≠ x := by
  by_contra! h
  obtain ⟨a, _⟩ := S.cases_point x
  obtain ⟨ha, he⟩ := hr x a
  by_cases hm : a ∈ x.view
  · apply (S.isCut a).ne_top
    rw [← he, mk_eq_top]
    exact Set.finite_empty.subset fun g hg => (hg (by change a ∈ (g • x).view; rwa [h])).elim
  · apply (S.isCut a).ne_bot
    rw [← he, mk_eq_bot]
    refine Set.finite_empty.subset fun g hg => (hm ?_).elim
    change a ∈ (g • x).view at hg
    rwa [h] at hg

/- The tree of a discrete system with finite side stabilizers and recovered sides
witnesses a nontrivial splitting over finite subgroups. -/
theorem splits (hd : S.Discrete) (hp : S.Proper) (hr : S.Recovers) : SplitsOverFinite G :=
  ⟨S.Point, inferInstance, S.graph, inferInstance, S.isTree hd, S.no_fixed hr, S.noInversions,
    S.edge_finite hp⟩

private theorem crosses {x y : S.Point} (h : S.graph.Adj x y) (a : S.sides)
    (hx : a ∈ x.view) (hy : a ∉ y.view) : x = S.tip a ∧ y = S.mid a := by
  obtain ⟨b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · rw [tip_view] at hx
    rw [hx.resolve_right hy]
    exact ⟨rfl, rfl⟩
  · rw [tip_view] at hy
    exact (hy (Or.inr hx)).elim

/- For a system with finite side stabilizers the transporter between two sides is finite. -/
theorem transporter_finite (hp : S.Proper) (a b : S.sides) :
    {g : G | g • b = a}.Finite := by
  by_cases h : ∃ k : G, k • b = a
  · obtain ⟨k, rfl⟩ := h
    have := hp b
    apply ((Set.toFinite (stabilizer G b.val : Set G)).image (k * ·)).subset
    intro g hg
    have he : (k⁻¹ * g) • b = b := by rw [mul_smul, hg, inv_smul_smul]
    exact ⟨k⁻¹ * g, congrArg Subtype.val he, mul_inv_cancel_left k g⟩
  · exact Set.finite_empty.subset fun g hg => (h ⟨g, hg⟩).elim

private theorem trace_step (hp : S.Proper) (a : S.sides) {x y : S.Point}
    (h : S.graph.Adj x y) : (S.traceSet x a \ S.traceSet y a).Finite := by
  obtain ⟨b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · apply (S.transporter_finite hp a b).subset
    rintro g ⟨hg, hn⟩
    change a ∈ (g • S.tip b).view at hg
    change a ∉ (g • S.mid b).view at hn
    rw [smul_tip, tip_view] at hg
    rw [smul_mid] at hn
    exact (hg.resolve_right hn).symm
  · apply Set.finite_empty.subset
    rintro g ⟨hg, hn⟩
    change a ∈ (g • S.mid b).view at hg
    change a ∉ (g • S.tip b).view at hn
    rw [smul_mid] at hg
    rw [smul_tip, tip_view] at hn
    exact (hn (Or.inr hg)).elim

/- In a discrete system with finite side stabilizers, changing the basepoint changes each trace by
only finitely many elements. -/
private theorem trace_diff (hd : S.Discrete) (hp : S.Proper) (x y : S.Point) (a : S.sides) :
    (S.traceSet x a \ S.traceSet y a).Finite := by
  have path := (reachable_iff_reflTransGen _ _).mp ((S.isTree hd).connected x y)
  induction path with
  | refl => simp
  | @tail z y _ h ih =>
    apply (ih.union (S.trace_step hp a h)).subset
    rintro g ⟨hg, hn⟩
    by_cases hz : g ∈ S.traceSet z a
    · exact Or.inr ⟨hz, hn⟩
    · exact Or.inl ⟨hg, hz⟩

/- Each trace in a discrete system with finite side stabilizers is almost invariant. -/
theorem trace_almostInvariant (hd : S.Discrete) (hp : S.Proper) (x : S.Point) (a : S.sides) :
    AlmostInvariant (S.traceSet x a) := by
  intro g
  apply (S.trace_diff hd hp x (g • x) a).subset
  rintro k ⟨hk, hn⟩
  refine ⟨hk, fun h => hn ?_⟩
  change a ∈ ((k * g) • x).view
  rw [mul_smul]
  exact h

/- In a discrete system with finite side stabilizers, it suffices for recovering the sides to
identify each class at a single point, which may vary with the side. -/
theorem recovers_of_exists (hd : S.Discrete) (hp : S.Proper)
    (h : ∀ a : S.sides, ∃ x, EndAlg.mk _ (S.trace_almostInvariant hd hp x a) = a.val) :
    S.Recovers := by
  intro x a
  obtain ⟨y, hy⟩ := h a
  exact ⟨S.trace_almostInvariant hd hp x a, (mk_eq_mk.mpr
    ⟨S.trace_diff hd hp x y a, S.trace_diff hd hp y x a⟩).trans hy⟩

private theorem same_side (hd : S.Discrete) (a : S.sides) (P : S.Point → Prop)
    (ht : P (S.tip a)) (hm : ¬ P (S.mid a))
    (cross : ∀ x y, S.graph.Adj x y → P x → ¬ P y → x = S.tip a ∧ y = S.mid a)
    (x : S.Point) : a ∈ x.view ↔ P x := by
  have path := (reachable_iff_reflTransGen _ _).mp ((S.isTree hd).connected (S.tip a) x)
  induction path with
  | refl => exact iff_of_true (S.self_mem_tip a) ht
  | @tail y z _ h ih =>
    constructor
    · intro hz
      by_contra hn
      by_cases hy : a ∈ y.view
      · exact (S.self_notMem_mid a) ((cross y z h (ih.mp hy) hn).2 ▸ hz)
      · exact hn ((S.crosses h.symm a hz hy).1.symm ▸ ht)
    · intro hz
      by_contra hn
      by_cases hy : P y
      · exact hm ((S.crosses h a (ih.mpr hy) hn).2 ▸ hz)
      · exact hn ((cross z y h.symm hz hy).1.symm ▸ S.self_mem_tip a)

private theorem image_side (hd : S.Discrete) (f : S.Point → S.Point) (hi : Function.Injective f)
    (hf : ∀ x y, S.graph.Adj x y → S.graph.Adj (f x) (f y)) (a : S.sides) :
    ∃ b : S.sides, (∀ x, a ∈ x.view ↔ b ∈ (f x).view) ∨ (∀ x, a ∈ x.view ↔ b ∉ (f x).view) := by
  obtain ⟨b, ⟨ht, hm⟩ | ⟨hm, ht⟩⟩ := hf _ _ (S.adjacent a)
  · refine ⟨b, Or.inl (S.same_side hd a (fun x => b ∈ (f x).view) ?_ ?_ ?_)⟩
    · rw [ht]; exact S.self_mem_tip b
    · rw [hm]; exact S.self_notMem_mid b
    intro x y h hx hy
    obtain ⟨h₁, h₂⟩ := S.crosses (hf x y h) b hx hy
    exact ⟨hi (h₁.trans ht.symm), hi (h₂.trans hm.symm)⟩
  · refine ⟨b, Or.inr (S.same_side hd a (fun x => b ∉ (f x).view) ?_ ?_ ?_)⟩
    · rw [ht]; exact S.self_notMem_mid b
    · rw [hm]; exact not_not.mpr (S.self_mem_tip b)
    intro x y h hx hy
    obtain ⟨h₁, h₂⟩ := S.crosses (hf y x h.symm) b (not_not.mp hy) hx
    exact ⟨hi (h₂.trans ht.symm), hi (h₁.trans hm.symm)⟩

private theorem image_mem (hd : S.Discrete) (hr : S.Recovers) (φ : MulAut G)
    (f : S.Point → S.Point) (hi : Function.Injective f)
    (ha : ∀ (g : G) x, f (g • x) = φ g • f x)
    (hf : ∀ x y, S.graph.Adj x y → S.graph.Adj (f x) (f y)) (a : S.sides) :
    φ • a.val ∈ S.sides := by
  let x := S.tip a
  obtain ⟨h₁, e₁⟩ := hr x a
  obtain ⟨b, h⟩ := S.image_side hd f hi hf a
  obtain ⟨h₂, e₂⟩ := hr (f x) b
  rw [← e₁, aut_smul_mk]
  rcases h with h | h
  · have e : (fun g => φ⁻¹ g) ⁻¹' S.traceSet x a = S.traceSet (f x) b := by
      ext g
      change a ∈ (φ⁻¹ g • x).view ↔ b ∈ (g • f x).view
      rw [h, ha, MulAut.apply_inv_self]
    have eq : EndAlg.mk _ (h₁.image φ) = EndAlg.mk _ h₂ := by congr 1
    rw [eq, e₂]
    exact b.property
  · have e : (fun g => φ⁻¹ g) ⁻¹' S.traceSet x a = (S.traceSet (f x) b)ᶜ := by
      ext g
      change a ∈ (φ⁻¹ g • x).view ↔ b ∉ (g • f x).view
      rw [h, ha, MulAut.apply_inv_self]
    have eq : EndAlg.mk _ (h₁.image φ) = EndAlg.mk _ h₂.compl := by congr 1
    rw [eq, ← compl_mk (hA := h₂), e₂]
    exact (S.flip b).property

/- In a realization of a discrete system with recovered sides the liftable classes
are exactly the setwise stabilizer of the system. -/
private theorem stabilizer_iff_lifts (hd : S.Discrete) (hr : S.Recovers) {T : Diagram G}
    (R : T.Realization S.Point) (he : ∀ x y, R.d x y = 1 ↔ S.graph.Adj x y) (p : Outer G) :
    p ∈ stabilizer (Outer G) S.cells ↔ R.Lifts p := by
  refine ⟨S.lifts R he p, ?_⟩
  rintro ⟨φ, f, rfl, hf, ha, hadj⟩
  let q := (QuotientGroup.mk φ : Outer G)
  have hsub : (fun s => q • s) '' S.cells ⊆ S.cells := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨a, ha'⟩ := s.exists_mem
    obtain ⟨t, ht, hat⟩ := S.image_mem hd hr φ f hf.injective ha
      (fun x y h => (he _ _).mp (hadj _ _ ((he _ _).mpr h))) ⟨a, s, hs, ha'⟩
    change φ • s ∈ S.cells
    rw [FinSplitting.eq_of_mem (FinSplitting.aut_smul_mem ha') hat]
    exact ht
  apply mem_stabilizer_iff.mpr
  change (fun s => q • s) '' S.cells = S.cells
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_image_of_injective _
    (MulAction.injective q)]) S.finite

/- For a discrete system with recovered sides and a realization by a diagram without
inversions and with finite edge groups, hyperbolic vertex groups with finitely presented
outer groups give a finitely presented pointwise stabilizer of the system. -/
theorem fp_fixingSubgroup (hd : S.Discrete) (hr : S.Recovers) {T : Diagram G}
    (R : T.Realization S.Point) (he : ∀ x y, R.d x y = 1 ↔ S.graph.Adj x y)
    (hn : ∀ d, T.rev d ≠ d) (hf : ∀ d, Finite (T.edge d))
    (hv : ∀ i, Group.IsHyperbolic (T.V i))
    (hfp : ∀ i, Group.IsFinitelyPresented (Outer (T.V i))) :
    Group.IsFinitelyPresented (fixingSubgroup (Outer G) S.cells) :=
  S.fp_pointwise R he hn hf hv hfp fun p => (S.stabilizer_iff_lifts hd hr R he p).mpr

private theorem smaller (hp : S.Proper) (hr : S.Recovers) (a : S.sides) : ∃ b : S.sides, b < a := by
  by_contra h
  obtain ⟨ha, he⟩ := hr (S.tip a) a
  apply (S.isCut a).ne_bot
  rw [← he, mk_eq_bot]
  apply (S.transporter_finite hp a a).subset
  intro g hg
  change a ∈ (g • S.tip a).view at hg
  rw [smul_tip] at hg
  rcases hg with k | k
  · exact k.eq_or_lt.resolve_right fun hl => h ⟨_, hl⟩
  · exact (h ⟨_, k⟩).elim

/- Between two strictly nested sides in a discrete system one can take the last
side before the larger one, sharing its endpoint. -/
theorem before (hd : S.Discrete) {c a : S.sides} (hca : c < a) :
    ∃ b : S.sides, c ≤ b ∧ b < a ∧ S.tip (S.flip b) = S.tip a := by
  let U := {b : S.sides | c ≤ b ∧ b < a}
  have hu : U.Finite := by
    apply ((hd c a).insert c).subset
    intro b hb
    rcases hb.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h, hb.2⟩
  obtain ⟨b, hb, hm⟩ := hu.exists_maximal ⟨c, le_rfl, hca⟩
  refine ⟨b, hb.1, hb.2, S.tip_eq_of_gap hb.2 ?_⟩
  intro z hz hza
  exact hz.not_ge (hm ⟨hb.1.trans hz.le, hza⟩ hz.le)

/- In a discrete system with finite side stabilizers and recovered sides, every side has a strictly
smaller side sharing an endpoint. -/
theorem next_smaller (hd : S.Discrete) (hp : S.Proper) (hr : S.Recovers) (a : S.sides) :
    ∃ b : S.sides, b < a ∧ S.tip (S.flip b) = S.tip a := by
  obtain ⟨c, hca⟩ := S.smaller hp hr a
  obtain ⟨b, -, h⟩ := S.before hd hca
  exact ⟨b, h⟩

/- For a discrete system with finite side stabilizers and recovered sides, every point
of the subdivided tree has at least two neighbours. -/
theorem noLeaves (hd : S.Discrete) (hp : S.Proper) (hr : S.Recovers) (x y : S.Point) :
    ∃ z, S.graph.Adj x z ∧ z ≠ y := by
  obtain ⟨a, rfl | rfl⟩ := S.cases_point x
  · by_cases h : S.mid a = y
    · subst y
      obtain ⟨b, hb, he⟩ := S.next_smaller hd hp hr a
      have he' := S.adjacent (S.flip b)
      rw [he, mid_flip] at he'
      refine ⟨S.mid b, he', fun eq => S.self_notMem_mid a ?_⟩
      rw [← eq]
      exact Or.inl hb
    exact ⟨_, S.adjacent a, h⟩
  · by_cases h : S.tip a = y
    · subst y
      have he := S.adjacent (S.flip a)
      rw [mid_flip] at he
      refine ⟨_, he.symm, fun eq => (S.isCut a).ne_top ?_⟩
      have hflip := S.side_unique eq (S.mid_flip a)
      have hle : a.valᶜ ≤ a.val := (congrArg Subtype.val hflip).le
      exact (sup_eq_left.mpr hle).symm.trans sup_compl_eq_top
    exact ⟨_, (S.adjacent a).symm, h⟩

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.SplittingSystem
