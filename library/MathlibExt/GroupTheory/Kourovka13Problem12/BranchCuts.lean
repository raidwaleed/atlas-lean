/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.BranchProjection
public import MathlibExt.GroupTheory.Kourovka13Problem12.Transport
import Mathlib.Tactic.Group

/-!
# Extending the cut of a vertex group to the ambient group
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open SimpleGraph MulAction CerednikDrinfeld.Mumford EndAlg

variable {G X Y : Type*} [Group G] {T : SimpleGraph X} {U : SimpleGraph Y}

namespace TreeSides

/- Reversing an edge complements its half-tree. -/
theorem half_compl (ht : T.IsTree) {a b : X} (e : T.Adj a b) :
    (half T a b)ᶜ = half T b a := by
  ext x
  change ¬ T.dist a x < T.dist b x ↔ T.dist b x < T.dist a x
  have h := ht.dist_ne_of_adj x e
  rw [T.dist_comm (u := x), T.dist_comm (u := x)] at h
  omega

/- A point in one half-tree does not lie between two points of the opposite half-tree. -/
theorem not_between_half (ht : T.IsTree) {a b x y z : X} (e : T.Adj a b)
    (hx : x ∉ half T a b) (hy : y ∈ half T a b) (hz : z ∈ half T a b) :
    T.dist y z < T.dist y x + T.dist x z := by
  have hx' : x ∈ half T b a := (half_compl ht e) ▸ (show x ∈ (half T a b)ᶜ from hx)
  have h₁ := through ht e hy hx'
  have h₂ := through ht e hz hx'
  have hu := ht.connected.dist_triangle (u := y) (v := a) (w := z)
  have hpos : 0 < T.dist a x := Nat.pos_of_ne_zero fun h => by
    have := ht.connected.dist_eq_zero_iff.mp h
    change T.dist b x < T.dist a x at hx'
    omega
  rw [T.dist_comm (u := z) (v := a), T.dist_comm (u := z) (v := x)] at h₂
  omega

/- Only finitely many translates of a path cross a fixed edge when edge stabilizers
are finite. -/
theorem finite_half_change [MulAction G X] [GraphAction G T] (ht : T.IsTree)
    (he : ∀ x y : X, T.Adj x y → Finite (stabilizer G x ⊓ stabilizer G y : Subgroup G))
    {a b : X} (e : T.Adj a b) (x y : X) :
    {g : G | g • x ∈ half T a b ∧ g • y ∉ half T a b}.Finite := by
  have hst (d : T.Dart) : Finite (stabilizer G d) := by
    have := he d.fst d.snd d.adj
    have h : stabilizer G d ≤ stabilizer G d.fst ⊓ stabilizer G d.snd := by
      intro g hg
      have he := mem_stabilizer_iff.mp hg
      exact ⟨congrArg (fun d : T.Dart => d.fst) he, congrArg (fun d : T.Dart => d.snd) he⟩
    exact Finite.of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)
  have h := (reachable_iff_reflTransGen _ _).mp (ht.connected x y)
  induction h with
  | refl => simp
  | @tail y z _ h ih =>
    let d : T.Dart := ⟨(y, z), h⟩
    let d' : T.Dart := ⟨(a, b), e⟩
    refine (ih.union (finite_smul_mem (G := G) d (Set.finite_singleton d'))).subset ?_
    rintro g ⟨hx, hz⟩
    by_cases hy : g • y ∈ half T a b
    · have hz' : g • z ∈ half T b a := by rw [← half_compl ht e]; exact hz
      obtain ⟨h₁, h₂⟩ := cross ht e (GraphAction.smul_adj g h) hy hz'
      exact Or.inr (show g • d = d' from Dart.ext _ _ (Prod.ext h₁ h₂))
    exact Or.inl ⟨hx, hy⟩

end TreeSides

private theorem nested_of_subsets {A B : Set G} (ha : AlmostInvariant A) (hb : AlmostInvariant B)
    (h : A ⊆ B ∨ A ⊆ Bᶜ ∨ Aᶜ ⊆ B ∨ Aᶜ ⊆ Bᶜ) : Nested (mk A ha) (mk B hb) := by
  unfold Nested
  rw [compl_mk, compl_mk]
  have aux {U V : Set G} {hu : AlmostInvariant U} {hv : AlmostInvariant V}
      (h : U ⊆ V) : mk U hu ≤ mk V hv := mk_le_mk.mpr (by
    rw [Set.sdiff_eq_empty.mpr h]; exact Set.finite_empty)
  exact h.imp aux (Or.imp aux (Or.imp aux aux))

/- Two almost invariant sets are nested if one is constant on part of a partition
and the other on its complement. -/
theorem nested_of_constant {A B : Set G} (ha : AlmostInvariant A) (hb : AlmostInvariant B)
    (P : G → Prop) (h₁ : ∀ g h, P g → P h → (g ∈ A ↔ h ∈ A))
    (h₂ : ∀ g h, ¬ P g → ¬ P h → (g ∈ B ↔ h ∈ B)) : Nested (mk A ha) (mk B hb) := by
  classical
  have c : A ⊆ {g | ¬ P g} ∨ Aᶜ ⊆ {g | ¬ P g} := by
    by_cases h : ∃ g ∈ A, P g
    · obtain ⟨g, hg, hp⟩ := h
      exact Or.inr fun k hk hpk => hk ((h₁ _ _ hp hpk).mp hg)
    exact Or.inl fun k hk hpk => h ⟨k, hk, hpk⟩
  have d : {g | ¬ P g} ⊆ B ∨ {g | ¬ P g} ⊆ Bᶜ := by
    by_cases h : ∃ g ∈ B, ¬ P g
    · obtain ⟨g, hg, hp⟩ := h
      exact Or.inl fun k hk => (h₂ _ _ hp hk).mp hg
    exact Or.inr fun k hk hpk => h ⟨k, hpk, hk⟩
  apply nested_of_subsets ha hb
  rcases c with c | c <;> rcases d with d | d
  · exact Or.inl (c.trans d)
  · exact Or.inr (Or.inl (c.trans d))
  · exact Or.inr (Or.inr (Or.inl (c.trans d)))
  · exact Or.inr (Or.inr (Or.inr (c.trans d)))

open TreeSides

variable [MulAction G X] [GraphAction G T] {x : X} [MulAction (stabilizer G x) Y]
    [GraphAction (stabilizer G x) U]

/- A map of the group which is equivariant for the stabilizer of `x` and constant on
the inverse images of all branches based at `x`. -/
structure BranchMap (G : Type*) [Group G] {X : Type*} [MulAction G X] (T : SimpleGraph X)
    (x : X) (Y : Type*) [MulAction (stabilizer G x) Y] where
  /- The projection on the group. -/
  proj : G → Y
  /- Left multiplication by vertex group elements acts on projected values. -/
  equiv : ∀ (h : stabilizer G x) (g : G), proj (h.val * g) = h • proj g
  /- Elements in the same branch have the same value. -/
  branch : ∀ g h : G, T.dist (g • x) (h • x) < T.dist (g • x) x + T.dist x (h • x) →
    proj g = proj h

namespace BranchMap

variable (ρ : BranchMap G T x Y)

omit [GraphAction G T] in
/- On the vertex group the map is the orbit map of its value at `1`. -/
private theorem on_vertex (h : stabilizer G x) : ρ.proj h.val = h • ρ.proj 1 := by
  simpa only [mul_one] using ρ.equiv h 1

/- The pullback of a half-tree in the target action. -/
def part (U : SimpleGraph Y) (a b : Y) : Set G := ρ.proj ⁻¹' half U a b

variable (ht : T.IsTree) (hu : U.IsTree)
    (he : ∀ a b : Y, U.Adj a b → Finite (stabilizer (stabilizer G x) a ⊓
        stabilizer (stabilizer G x) b : Subgroup (stabilizer G x))) {a b : Y}

include ht hu he in
/- Pulling a half-tree back along a branch map gives an almost invariant set when
the target tree has finite edge stabilizers. -/
theorem almostInvariant (e : U.Adj a b) : AlmostInvariant (ρ.part U a b) := by
  intro s
  let D := {g : G | ρ.proj g ∈ half U a b ∧ ρ.proj (g * s) ∉ half U a b}
  have hf (y : X) : {g : G | g ∈ D ∧ g⁻¹ • x = y}.Finite := by
    by_cases hy : ∃ k : G, k⁻¹ • x = y
    · obtain ⟨k, rfl⟩ := hy
      apply ((finite_half_change hu he e (ρ.proj k) (ρ.proj (k * s))).image
        (fun h : stabilizer G x => h.val * k)).subset
      rintro g ⟨⟨hg, hn⟩, h⟩
      have hmem : g * k⁻¹ ∈ stabilizer G x := by
        rw [mem_stabilizer_iff, mul_smul, ← h, smul_inv_smul]
      let u : stabilizer G x := ⟨_, hmem⟩
      have eq : u.val * k = g := inv_mul_cancel_right _ _
      refine ⟨u, ?_, eq⟩
      change u • ρ.proj k ∈ _ ∧ u • ρ.proj (k * s) ∉ _
      rw [← ρ.equiv, ← ρ.equiv, ← mul_assoc, eq]
      exact ⟨hg, hn⟩
    exact Set.finite_empty.subset fun g hg => (hy ⟨g, hg.2⟩).elim
  apply ((finite_interval ht x (s • x)).biUnion (fun y _ => hf y)).subset
  rintro g ⟨hg, hn⟩
  refine Set.mem_iUnion₂.mpr ⟨g⁻¹ • x, ?_, ⟨hg, hn⟩, rfl⟩
  change T.dist x (g⁻¹ • x) + T.dist (g⁻¹ • x) (s • x) = T.dist x (s • x)
  apply le_antisymm _ ht.connected.dist_triangle
  by_contra! h
  have h₁ := dist_smul (T := T) g x (g⁻¹ • x)
  have h₂ := dist_smul (T := T) g (g⁻¹ • x) (s • x)
  rw [smul_inv_smul] at h₁ h₂
  have eq := ρ.branch g (g * s) (by rw [mul_smul, TreeSides.dist_smul, h₁, h₂]; exact h)
  apply hn
  change ρ.proj (g * s) ∈ half U a b
  rw [← eq]
  exact hg

include ht in
private lemma nested_outside (A : Set Y) (ha : AlmostInvariant (ρ.proj ⁻¹' A))
    (g : G) (hg : g • x ≠ x) :
    Nested (EndAlg.mk _ ha) (g • EndAlg.mk _ ha) := by
  rw [EndAlg.smul_mk]
  let P (k : G) := T.dist (g • x) (k • x) < T.dist (g • x) x + T.dist x (k • x)
  have h (k : G) (hk : ¬ P k) : ρ.proj (g⁻¹ * k) = ρ.proj g⁻¹ := by
    apply ρ.branch
    rw [mul_smul, ← TreeSides.dist_smul g, ← TreeSides.dist_smul g _ x,
      ← TreeSides.dist_smul g x (g⁻¹ • x), smul_inv_smul, smul_inv_smul]
    have hpos : 0 < T.dist (g • x) x := Nat.pos_of_ne_zero (mt ht.connected.dist_eq_zero_iff.mp hg)
    rw [T.dist_comm (u := k • x) (v := x), T.dist_comm (u := k • x) (v := g • x)]
    unfold P at hk
    omega
  apply nested_of_constant _ _ P
  · intro k l hk hl
    change ρ.proj k ∈ A ↔ ρ.proj l ∈ A
    rw [← ρ.branch _ _ hk, ← ρ.branch _ _ hl]
  intro k l hk hl
  change ρ.proj (g⁻¹ * k) ∈ A ↔ ρ.proj (g⁻¹ * l) ∈ A
  rw [h k hk, h l hl]

omit [GraphAction G T] in
include hu in
private lemma nested_inside (e : U.Adj a b) (ha : AlmostInvariant (ρ.part U a b))
    (g : stabilizer G x) : Nested (EndAlg.mk _ ha) (g.val • EndAlg.mk _ ha) := by
  rw [EndAlg.smul_mk]
  apply nested_of_subsets
  have h : (fun z => g.val⁻¹ * z) ⁻¹' ρ.part U a b = ρ.proj ⁻¹' half U (g • a) (g • b) := by
    ext k
    change U.dist a (ρ.proj ((g⁻¹ : stabilizer G x).val * k)) <
      U.dist b (ρ.proj ((g⁻¹ : stabilizer G x).val * k)) ↔
      U.dist (g • a) (ρ.proj k) < U.dist (g • b) (ρ.proj k)
    rw [ρ.equiv, ← TreeSides.dist_smul g a _, ← TreeSides.dist_smul g b _, smul_inv_smul]
  have eg := GraphAction.smul_adj g e
  rw [h, part, ← Set.preimage_compl, ← Set.preimage_compl, half_compl hu e, half_compl hu eg]
  rcases nested_half hu eg e with h | h | h | h
  · exact Or.inl (Set.preimage_mono h)
  · exact Or.inr (Or.inl (Set.preimage_mono h))
  · exact Or.inr (Or.inr (Or.inl (Set.preimage_mono h)))
  · exact Or.inr (Or.inr (Or.inr (Set.preimage_mono h)))

omit [GraphAction G T] [GraphAction (stabilizer G x) U] in
/- The trace on the vertex group is exactly the trace of the half-tree. -/
theorem trace (U : SimpleGraph Y) (a b : Y) :
    (stabilizer G x).subtype ⁻¹' ρ.part U a b = orbitSide (stabilizer G x) U (ρ.proj 1) a b := by
  ext h
  change ρ.proj h.val ∈ half U a b ↔ h • ρ.proj 1 ∈ half U a b
  rw [ρ.on_vertex]

include ht hu in
/- The pullback of a half-tree with two infinite vertex group traces gives a nontrivial
cut nested with all its translates. -/
theorem isCut (e : U.Adj a b) (ha : AlmostInvariant (ρ.part U a b))
    (h₁ : (orbitSide (stabilizer G x) U (ρ.proj 1) a b).Infinite)
    (h₂ : (orbitSide (stabilizer G x) U (ρ.proj 1) b a).Infinite) : IsCut (EndAlg.mk _ ha) := by
  rw [← ρ.trace U a b] at h₁
  rw [← orbit_compl hu (ρ.proj 1) e, ← ρ.trace U a b, ← Set.preimage_compl] at h₂
  refine ⟨fun h => h₁ ((mk_eq_bot.mp h).preimage (stabilizer G x).subtype_injective.injOn),
    fun h => h₂ ((mk_eq_top.mp h).preimage (stabilizer G x).subtype_injective.injOn), ?_⟩
  intro g
  by_cases hg : g • x = x
  · exact ρ.nested_inside hu e ha ⟨g, hg⟩
  exact ρ.nested_outside ht (half U a b) ha g hg

end BranchMap

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
