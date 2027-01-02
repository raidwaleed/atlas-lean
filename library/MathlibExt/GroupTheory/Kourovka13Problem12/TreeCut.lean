/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.TreeSides
public import MathlibExt.GroupTheory.Kourovka13Problem12.EndAlgebra
public import MathlibExt.GroupTheory.Kourovka13Problem12.Reduction
import MathlibExt.GroupTheory.Kourovka13Problem12.Hull
import Mathlib.Algebra.Group.Pointwise.Set.Finite

/-!
# Splittings from actions on simplicial trees with finite edge stabilizers
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.TreeSides

open SimpleGraph MulAction CerednikDrinfeld.Mumford EndAlg

universe u v

variable {G : Type u} [Group G] {X : Type v}

/- The clopen half-tree on the `a` side of the edge from `a` to `b`, on vertices. -/
def half (T : SimpleGraph X) (a b : X) : Set X := {x | T.dist a x < T.dist b x}

variable {T : SimpleGraph X} (ht : T.IsTree) {a b c d : X}

include ht in
private theorem other (e : T.Adj a b) (x : X) : x ∉ half T a b ↔ x ∈ half T b a := by
  have hn := ht.dist_ne_of_adj x e
  rw [T.dist_comm (u := x), T.dist_comm (u := x)] at hn
  change ¬ T.dist a x < T.dist b x ↔ T.dist b x < T.dist a x
  omega

include ht in
private theorem same_end (e : T.Adj a b) (f : T.Adj c d)
    (ha : a ∈ half T c d) (hb : b ∈ half T c d) :
    half T d c ⊆ half T a b ∨ half T d c ⊆ half T b a := by
  have eq (x) (hx : x ∈ half T d c) : x ∈ half T a b ↔ d ∈ half T a b := by
    change T.dist a x < T.dist b x ↔ T.dist a d < T.dist b d
    have h₁ := through ht f.symm (x := x) (y := a) hx ha
    have h₂ := through ht f.symm (x := x) (y := b) hx hb
    rw [T.dist_comm (u := a) (v := x), T.dist_comm (u := b) (v := x), h₁, h₂,
      T.dist_comm (u := a) (v := d), T.dist_comm (u := b) (v := d)]
    omega
  by_cases h : d ∈ half T a b
  · exact Or.inl fun x hx => (eq x hx).mpr h
  · exact Or.inr fun x hx => (other ht e x).mp (mt (eq x hx).mp h)

include ht in
/- Two unoriented edges of a tree always have two disjoint half-trees. -/
theorem nested_half (e : T.Adj a b) (f : T.Adj c d) :
    half T c d ⊆ half T a b ∨ half T c d ⊆ half T b a ∨
    half T d c ⊆ half T a b ∨ half T d c ⊆ half T b a := by
  by_cases ha : a ∈ half T c d <;> by_cases hb : b ∈ half T c d
  · exact Or.inr (Or.inr (same_end ht e f ha hb))
  · obtain ⟨rfl, rfl⟩ := cross ht f e ha ((other ht f _).mp hb)
    exact Or.inl Set.Subset.rfl
  · obtain ⟨rfl, rfl⟩ := cross ht f e.symm hb ((other ht f _).mp ha)
    exact Or.inr (Or.inl Set.Subset.rfl)
  · exact (same_end ht e f.symm ((other ht f _).mp ha) ((other ht f _).mp hb)).elim
      Or.inl (fun h => Or.inr (Or.inl h))

variable [MulAction G X]

/- The group elements taking a point to a specified half-tree. -/
def orbitSide (G : Type u) [Group G] [MulAction G X] (T : SimpleGraph X) (p a b : X) : Set G :=
  {g : G | g • p ∈ half T a b}

variable [GraphAction G T] (p : X)

include ht in
omit [GraphAction G T] in
/- The two halves of an edge partition an orbit. -/
theorem orbit_compl (e : T.Adj a b) : (orbitSide G T p a b)ᶜ = orbitSide G T p b a := by
  ext g
  exact other ht e (g • p)

/- Left translation of an orbit trace amounts to translating the edge. -/
private theorem orbit_smul (g : G) (a b : X) :
    (fun x => g⁻¹ * x) ⁻¹' orbitSide G T p a b = orbitSide G T p (g • a) (g • b) := by
  ext k
  change T.dist a ((g⁻¹ * k) • p) < T.dist b ((g⁻¹ * k) • p) ↔
    T.dist (g • a) (k • p) < T.dist (g • b) (k • p)
  rw [mul_smul, ← dist_smul (T := T) g a (g⁻¹ • k • p),
    ← dist_smul (T := T) g b (g⁻¹ • k • p), smul_inv_smul]

include ht in
omit [GraphAction G T] in
private theorem nested_orbit (e : T.Adj a b) (f : T.Adj c d) :
    orbitSide G T p c d ⊆ orbitSide G T p a b ∨ orbitSide G T p c d ⊆ (orbitSide G T p a b)ᶜ ∨
    (orbitSide G T p c d)ᶜ ⊆ orbitSide G T p a b ∨
      (orbitSide G T p c d)ᶜ ⊆ (orbitSide G T p a b)ᶜ := by
  rw [orbit_compl ht p e, orbit_compl ht p f]
  rcases nested_half ht e f with h | h | h | h
  · exact Or.inl (fun _ hx => h hx)
  · exact Or.inr (Or.inl (fun _ hx => h hx))
  · exact Or.inr (Or.inr (Or.inl (fun _ hx => h hx)))
  · exact Or.inr (Or.inr (Or.inr (fun _ hx => h hx)))

variable (he : ∀ x y : X, T.Adj x y → Finite (stabilizer G x ⊓ stabilizer G y : Subgroup G))

include ht he in
private theorem step_finite (e : T.Adj a b) {x y : X} (f : T.Adj x y) :
    (orbitSide G T x a b \ orbitSide G T y a b).Finite := by
  let H := stabilizer G x ⊓ stabilizer G y
  have := he _ _ f
  have hh (g : G) (hg : g ∈ orbitSide G T x a b \ orbitSide G T y a b) :
      g • x = a ∧ g • y = b := cross ht e (GraphAction.smul_adj g f) hg.1 ((other ht e _).mp hg.2)
  by_cases hn : (orbitSide G T x a b \ orbitSide G T y a b).Nonempty
  · obtain ⟨k, hk⟩ := hn
    apply ((Set.toFinite (H : Set G)).image (k * ·)).subset
    intro g hg
    refine ⟨k⁻¹ * g, ⟨?_, ?_⟩, mul_inv_cancel_left _ _⟩
    · change (k⁻¹ * g) • x = x
      rw [mul_smul, (hh g hg).1, ← (hh k hk).1, inv_smul_smul]
    · change (k⁻¹ * g) • y = y
      rw [mul_smul, (hh g hg).2, ← (hh k hk).2, inv_smul_smul]
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]; exact Set.finite_empty

include ht he in
/- A half-tree trace is almost invariant when edge stabilizers are finite. -/
theorem almostInvariant (e : T.Adj a b) : AlmostInvariant (orbitSide G T p a b) := by
  have move (q : X) : (orbitSide G T p a b \ orbitSide G T q a b).Finite := by
    have hr := (reachable_iff_reflTransGen _ _).mp (ht.connected p q)
    induction hr with
    | refl => simp
    | @tail r s _ h ih =>
      apply (ih.union (step_finite ht he e h)).subset
      rintro g ⟨hg, hn⟩
      by_cases hm : g ∈ orbitSide G T r a b
      · exact Or.inr ⟨hm, hn⟩
      · exact Or.inl ⟨hg, hm⟩
  intro g
  apply (move (g • p)).subset
  rintro k ⟨hk, hn⟩
  refine ⟨hk, fun h => hn ?_⟩
  change (k * g) • p ∈ half T a b
  rw [mul_smul]
  exact h

include ht he in
/- An edge with two infinite traces gives a splitting by a nontrivial self-nested cut. -/
theorem cut (e : T.Adj a b) (h₁ : (orbitSide G T p a b).Infinite)
    (h₂ : (orbitSide G T p b a).Infinite) :
    IsCut (EndAlg.mk _ (almostInvariant ht p he e)) := by
  refine ⟨fun h => h₁ (mk_eq_bot.mp h), ?_, ?_⟩
  · intro h
    apply h₂
    rw [← orbit_compl ht p e]; exact mk_eq_top.mp h
  intro g
  rw [smul_mk, Nested.comm]
  unfold Nested
  simp only [compl_mk, mk_le_mk, orbit_smul]
  have mono {A B : Set G} (h : A ⊆ B) : (A \ B).Finite := by
    rw [Set.sdiff_eq_empty.mpr h]; exact Set.finite_empty
  exact (nested_orbit (G := G) ht p e (GraphAction.smul_adj g e)).imp mono
    (Or.imp mono (Or.imp mono mono))

include ht in
private theorem separate {x y : X} (hne : x ≠ y) :
    ∃ z w : X, T.Adj x z ∧ T.Adj y w ∧ ∀ q, q ∈ half T z x ∨ q ∈ half T w y := by
  obtain ⟨z, hz, hzy⟩ := parent ht y x hne.symm
  obtain ⟨w, hw, hwx⟩ := parent ht x y hne
  rw [T.dist_comm (u := y), T.dist_comm (u := y)] at hzy
  rw [T.dist_comm (u := x), T.dist_comm (u := x)] at hwx
  refine ⟨z, w, hz, hw, fun q => ?_⟩
  by_contra! h
  have h₁ := through ht hz (x := q) ((other ht hz.symm q).mp h.1) hzy
  have h₂ := through ht hw (x := q) ((other ht hw.symm q).mp h.2) hwx
  have hne' := mt ht.connected.dist_eq_zero_iff.mp hne
  rw [T.dist_comm (u := y) (v := x)] at h₂
  omega

include ht in
private theorem outgoing [Infinite G] (hn : ∀ x : X, ∃ g : G, g • x ≠ x) (x : X) :
    ∃ y, T.Adj x y ∧ (orbitSide G T p y x).Infinite := by
  by_contra h
  have small (z) (hz : T.Adj x z) : (orbitSide G T p z x).Finite := by
    by_contra hf
    exact h ⟨z, hz, hf⟩
  obtain ⟨g, hg⟩ := hn x
  obtain ⟨z, w, hz, hw, hc⟩ := separate ht (Ne.symm hg)
  have hw' : T.Adj x (g⁻¹ • w) := by simpa using GraphAction.smul_adj g⁻¹ hw
  have hf := (small _ hw').preimage (mul_right_injective g⁻¹).injOn
  rw [orbit_smul, smul_inv_smul] at hf
  exact Set.infinite_univ (((small _ hz).union hf).subset (fun k _ => hc (k • p)))

include ht in
private theorem far_half [Infinite G] (hn : ∀ x : X, ∃ g : G, g • x ≠ x)
    (hsmall : ∀ a b, T.Adj a b → (orbitSide G T p b a).Infinite → (orbitSide G T p a b).Finite)
    (n : ℕ) : ∃ a b, T.Adj a b ∧ (orbitSide G T p a b).Finite ∧
      T.dist p a < T.dist p b ∧ n ≤ T.dist p a := by
  induction n with
  | zero =>
    obtain ⟨b, hb, hi⟩ := outgoing ht p hn p
    exact ⟨p, b, hb, hsmall _ _ hb hi, by rw [dist_self, dist_eq_one_iff_adj.mpr hb]; decide,
      Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨a, b, hab, hf, hd, hle⟩ := ih
    obtain ⟨c, hc, hi⟩ := outgoing ht p hn b
    have hne : c ≠ a := by rintro rfl; exact hi hf
    have hlt := (ht.dist_ne_of_adj p hc).lt_or_gt.resolve_right
      (fun h => hne (unique_lower ht hc hab.symm h hd))
    exact ⟨b, c, hc, hsmall _ _ hc hi, hlt, by omega⟩

include ht in
private theorem finite_container [Infinite G] (hn : ∀ x : X, ∃ g : G, g • x ≠ x)
    (hsmall : ∀ a b, T.Adj a b → (orbitSide G T p b a).Infinite → (orbitSide G T p a b).Finite)
    {K : Set G} (hk : K.Finite) (h1 : 1 ∈ K) :
    ∃ a b, T.Adj a b ∧ (orbitSide G T p a b).Finite ∧ K ⊆ orbitSide G T p a b := by
  let f (g : G) := T.dist p (g • p)
  obtain ⟨k, _, hmax⟩ := hk.exists_maximalFor f K ⟨1, h1⟩
  obtain ⟨a, b, hab, hf, hd, hle⟩ := far_half ht p hn hsmall (f k)
  rw [T.dist_comm (u := p), T.dist_comm (u := p)] at hd
  refine ⟨a, b, hab, hf, fun g hg => ?_⟩
  have hu : f g ≤ f k := le_of_not_gt fun h => h.not_ge (hmax hg h.le)
  by_contra h
  have eq := through ht hab hd ((other ht hab (g • p)).mp h)
  have hh : T.dist a (g • p) ≠ 0 := by
    have hh := (other ht hab (g • p)).mp h
    change T.dist b (g • p) < T.dist a (g • p) at hh
    omega
  unfold f at hu hle
  omega

include ht in
private theorem finite_same [Infinite G] (e : T.Adj a b) (h : (orbitSide G T p a b).Finite)
    (h1 : 1 ∈ orbitSide G T p a b) {g : G} (hg : g ∈ orbitSide G T p a b) :
    ∀ x ∈ orbitSide G T p a b, g * x ∈ orbitSide G T p a b := by
  let A := orbitSide G T p a b
  let B := (fun x => g⁻¹ * x) ⁻¹' A
  have hb : B.Finite := h.preimage (mul_right_injective g⁻¹).injOn
  have hb' : B = (g * ·) '' A := by
    ext x
    exact ⟨fun hx => ⟨g⁻¹ * x, hx, mul_inv_cancel_left _ _⟩, by
      rintro ⟨y, hy, rfl⟩; change g⁻¹ * (g * y) ∈ A; rwa [inv_mul_cancel_left]⟩
  have hcard : B.ncard = A.ncard := by
    rw [hb', Set.ncard_image_of_injective _ (mul_right_injective g)]
  have both : g ∈ B := by change g⁻¹ * g ∈ A; rwa [inv_mul_cancel]
  have nest : B ⊆ A ∨ B ⊆ Aᶜ ∨ Bᶜ ⊆ A ∨ Bᶜ ⊆ Aᶜ := by
    have hh := nested_orbit (G := G) ht p e (GraphAction.smul_adj g e)
    rw [← orbit_smul] at hh
    exact hh
  have sub : B ⊆ A := by
    rcases nest with hk | hk | hk | hk
    · exact hk
    · exact (hk both hg).elim
    · exact (Set.infinite_univ ((hb.union h).subset (fun x _ => by
        by_cases h' : x ∈ B
        · exact Or.inl h'
        · exact Or.inr (hk h')))).elim
    · exact (Set.eq_of_subset_of_ncard_le (Set.compl_subset_compl.mp hk) hcard.le hb).ge
  exact fun x hx => sub (by rw [hb']; exact Set.mem_image_of_mem _ hx)

include ht in
/- If an infinite finitely generated group acts on a tree without a global fixed vertex, some
edge cuts the orbit of a point into two sets with infinite preimages in the group. -/
theorem two_infinite [Infinite G] [Group.FG G] (hn : ∀ x : X, ∃ g : G, g • x ≠ x) :
    ∃ a b, T.Adj a b ∧ (orbitSide G T p a b).Infinite ∧ (orbitSide G T p b a).Infinite := by
  by_contra h
  have small (a b) (hab : T.Adj a b) (hi : (orbitSide G T p b a).Infinite) :
      (orbitSide G T p a b).Finite := by
    by_contra hf
    exact h ⟨a, b, hab, hf, hi⟩
  obtain ⟨D, hd, hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let K := insert (1 : G) (D ∪ (fun x => x⁻¹) ⁻¹' D)
  have hk : K.Finite := (hf.union (hf.preimage inv_injective.injOn)).insert _
  obtain ⟨a, b, e, ha, hs⟩ := finite_container ht p hn small hk (Or.inl rfl)
  have h₁ := hs (show 1 ∈ K from Or.inl rfl)
  apply Set.infinite_univ (ha.subset ?_)
  intro g hg₀
  clear hg₀
  have hg : g ∈ Subgroup.closure D := by rw [hd]; trivial
  induction hg using Subgroup.closure_induction_left with
  | one => exact h₁
  | mul_left x hx y _ ih => exact finite_same ht p e ha h₁ (hs (Or.inr (Or.inl hx))) y ih
  | inv_mul_cancel x hx y _ ih =>
    exact finite_same ht p e ha h₁ (hs (Or.inr (Or.inr (by simpa using hx)))) y ih

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.TreeSides

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

/- A finitely generated group which splits over a finite group has a splitting in its algebra of
ends. -/
theorem SplitsOverFinite.nonempty {G : Type*} [Group G] [Group.FG G]
    (h : SplitsOverFinite G) : Nonempty (FinSplitting G) := by
  obtain ⟨X, _, T, _, ht, hn, hi, he⟩ := h
  have : Infinite G := by
    apply not_finite_iff_infinite.mp
    intro hf
    obtain ⟨x, hx⟩ := exists_fixed_vertex ht G hi
    obtain ⟨g, hg⟩ := hn x
    exact hg (hx g)
  obtain ⟨p⟩ := ht.connected.nonempty
  obtain ⟨a, b, e, h₁, h₂⟩ := TreeSides.two_infinite ht p hn
  exact ⟨(TreeSides.cut ht p he e h₁ h₂).splitting⟩

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
