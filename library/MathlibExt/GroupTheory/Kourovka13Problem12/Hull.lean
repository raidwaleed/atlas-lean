/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.TreeSides
public import MathlibExt.GroupTheory.Kourovka13Problem12.Side
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Fixed vertices of finite groups and cocompact subtrees
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open MulAction SimpleGraph CerednikDrinfeld.Mumford

variable {X : Type*} {T : SimpleGraph X}

/- In a connected graph, a geodesic from a vertex of `side T u v` to a vertex outside this side
passes through `v`. -/
theorem dist_cross (hc : T.Connected) {u v a b : X} (ha : a ∈ side T u v) (hb : b ∉ side T u v) :
    T.dist a v + T.dist v b ≤ T.dist a b := by
  classical
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
  have he : s(u, v) ∈ p.edges := by
    by_contra h
    exact hb (Reachable.trans ha (reachable_deleteEdges_iff_exists_walk.mpr ⟨p, h⟩))
  have hv : v ∈ p.support := p.snd_mem_support_of_mem_edges he
  rw [← hp, ← p.take_spec hv, Walk.length_append]
  exact Nat.add_le_add (dist_le _) (dist_le _)

/- The first edge on the way to another vertex. -/
theorem exists_adj_side (hT : T.IsTree) {x y : X} (hxy : x ≠ y) :
    ∃ z, T.Adj x z ∧ y ∈ side T x z := by
  obtain ⟨p, hp⟩ := (hT.existsUnique_path x y).exists
  cases p with
  | nil => exact (hxy rfl).elim
  | @cons _ z _ h p =>
    refine ⟨z, h, reachable_deleteEdges_iff_exists_walk.mpr ⟨p, fun he => ?_⟩⟩
    exact ((Walk.cons_isPath_iff h p).mp hp).2 (p.fst_mem_support_of_mem_edges he)

/- A group acting on a tree without inversions and preserving a finite nonempty set of vertices
fixes a vertex. -/
theorem exists_fixed_of_finset (hT : T.IsTree) {H : Type*} [Group H] [MulAction H X]
    [GraphAction H T] (hinv : ∀ x y : X, T.Adj x y → ∀ h : H, h • x = y → h • y ≠ x)
    (V : Finset X) (hV : V.Nonempty) (hVi : ∀ h : H, ∀ v ∈ V, h • v ∈ V) :
    ∃ x : X, ∀ h : H, h • x = x := by
  classical
  let R (x : X) := V.sup fun v => T.dist x v
  have hR (x v : X) (hv : v ∈ V) : T.dist x v ≤ R x :=
    Finset.le_sup (f := fun v => T.dist x v) hv
  have hRs (k : H) (x : X) : R (k • x) = R x := by
    have key (k : H) (x : X) : R (k • x) ≤ R x := Finset.sup_le fun v hv => by
      have e : v = k • (k⁻¹ • v) := (smul_inv_smul k v).symm
      rw [e, TreeSides.dist_smul (T := T)]
      exact hR x _ (hVi k⁻¹ v hv)
    exact le_antisymm (key k x) (by simpa using key k⁻¹ (k • x))
  obtain ⟨p, hp⟩ := hV
  have hex : ∃ n, ∃ x, R x = n := ⟨_, p, rfl⟩
  obtain ⟨x, hx⟩ := Nat.find_spec hex
  have hmin (y : X) : R x ≤ R y := hx.le.trans (Nat.find_min' hex ⟨y, rfl⟩)
  have near (h : H) (hh : h • x ≠ x) : T.Adj x (h • x) := by
    obtain ⟨z, hz, hy⟩ := exists_adj_side hT (Ne.symm hh)
    by_cases he : h • x = z
    · rw [he]; exact hz
    have hyz : 0 < T.dist (h • x) z := Nat.pos_of_ne_zero fun h0 =>
      he ((hT.connected.dist_eq_zero_iff).mp h0)
    have small (v : X) (hv : v ∈ V) : T.dist z v + 1 ≤ R x := by
      by_cases hk : v ∈ side T x z
      · have h₁ := dist_cross hT.connected hk (notMem_side hT hz)
        rw [dist_eq_one_iff_adj.mpr hz.symm, dist_comm, dist_comm (u := v)] at h₁
        exact h₁.trans (hR x v hv)
      · have h₁ := dist_cross hT.connected hy hk
        have h₂ := hR (h • x) v hv
        rw [hRs] at h₂
        omega
    have : R z < R x := by
      rw [Finset.sup_lt_iff (Nat.lt_of_lt_of_le (Nat.succ_pos _) (small p hp))]
      exact fun v hv => small v hv
    exact absurd (hmin z) (not_le.mpr this)
  by_contra! hn
  obtain ⟨h, hh⟩ := hn x
  have h₁ := near h hh
  have h₂ : (h * h) • x ≠ x := by rw [mul_smul]; exact hinv _ _ h₁ h rfl
  have h₃ := near _ h₂
  have h₄ : T.Adj (h • x) ((h * h) • x) := by rw [mul_smul]; exact GraphAction.smul_adj h h₁
  exact hT.dist_ne_of_adj x h₄
    ((dist_eq_one_iff_adj.mpr h₁).trans (dist_eq_one_iff_adj.mpr h₃).symm)

/- A finite group acting on a tree without inversions fixes a vertex. -/
theorem exists_fixed_vertex (hT : T.IsTree) (H : Type*) [Group H] [Finite H] [MulAction H X]
    [GraphAction H T] (hinv : ∀ x y : X, T.Adj x y → ∀ h : H, h • x = y → h • y ≠ x) :
    ∃ x : X, ∀ h : H, h • x = x := by
  classical
  let _ := Fintype.ofFinite H
  obtain ⟨p⟩ := hT.connected.nonempty
  refine exists_fixed_of_finset hT hinv (Finset.univ.image fun g : H => g • p)
    (Finset.univ_nonempty.image _) ?_
  intro h x hx
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨h * g, Finset.mem_univ _, mul_smul _ _ _⟩
/- Finitely many edges have finitely many orientations. -/
private theorem finite_darts_of_edges {V : Type*} {K : SimpleGraph V} {E : Set (Sym2 V)}
    (hE : E.Finite) :
    {d : K.Dart | s(d.fst, d.snd) ∈ E}.Finite := by
  refine Set.Finite.preimage' (f := fun d : K.Dart => s(d.fst, d.snd)) hE fun e _ => ?_
  by_cases h : ∃ d : K.Dart, s(d.fst, d.snd) = e
  · obtain ⟨d, rfl⟩ := h
    refine (Set.toFinite {d, d.symm}).subset fun d' hd' => ?_
    exact (dart_edge_eq_iff d' d).mp hd'
  · exact Set.finite_empty.subset fun d hd => (h ⟨d, hd⟩).elim

/- Every vertex of a tree acted on by a finitely generated group lies on an invariant subtree
with finitely many orbits of vertices and edges. -/
theorem exists_cocompact_subtree {G : Type*} [Group G] [MulAction G X] [GraphAction G T]
    (hT : T.IsTree) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) (x : X) :
    ∃ (W : SubMulAction G X) (T' : SimpleGraph W) (_ : GraphAction G T'), T'.IsTree ∧ x ∈ W ∧
      (∀ a b, T'.Adj a b → T.Adj a.val b.val) ∧ Finite (orbitRel.Quotient G W) ∧
      Finite (orbitRel.Quotient G T'.Dart) := by
  classical
  have hp (s : G) : ∃ _ : T.Walk x (s • x), True := ⟨(hT.connected x (s • x)).some, trivial⟩
  choose p _ using hp
  let K : Set X := insert x (⋃ s ∈ S, {y | y ∈ (p s).support})
  have hK : K.Finite := (S.finite_toSet.biUnion fun s _ => List.finite_toSet _).insert _
  let W : SubMulAction G X := ⟨{y | ∃ g : G, ∃ k ∈ K, y = g • k}, by
    rintro g _ ⟨h, k, hk, rfl⟩
    exact ⟨g * h, k, hk, (mul_smul _ _ _).symm⟩⟩
  have hW (g : G) {k : X} (hk : k ∈ K) : g • k ∈ W := ⟨g, k, hk, rfl⟩
  have hKs {s : G} (hs : s ∈ S) {y : X} (hy : y ∈ (p s).support) : y ∈ K :=
    Or.inr (Set.mem_iUnion₂.mpr ⟨s, hs, hy⟩)
  let T' : SimpleGraph W :=
    { Adj a b := T.Adj a.val b.val ∧ ∃ g : G, ∃ s ∈ S, s(g • a.val, g • b.val) ∈ (p s).edges
      symm := ⟨fun a b h => ⟨h.1.symm, by
        obtain ⟨g, s, hs, h⟩ := h.2
        exact ⟨g, s, hs, by rwa [Sym2.eq_swap]⟩⟩⟩
      loopless := ⟨fun a h => h.1.ne rfl⟩ }
  let act : GraphAction G T' := ⟨fun k a b h => ⟨GraphAction.smul_adj k h.1, by
    obtain ⟨g, s, hs, h⟩ := h.2
    refine ⟨g * k⁻¹, s, hs, ?_⟩
    change s((g * k⁻¹) • (k • a.val), (g * k⁻¹) • (k • b.val)) ∈ _
    rwa [mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]⟩⟩
  have hx : x ∈ W := ⟨1, x, Or.inl rfl, (one_smul G x).symm⟩
  have along {s : G} (hs : s ∈ S) (g : G) {a b : X} (q : T.Walk a b)
      (hq : ∀ e ∈ q.edges, e ∈ (p s).edges) (ha : g • a ∈ W) :
      ∃ hb : g • b ∈ W, T'.Reachable ⟨g • a, ha⟩ ⟨g • b, hb⟩ := by
    induction q with
    | nil => exact ⟨ha, Reachable.refl _⟩
    | @cons a c b h q ih =>
      have he : s(a, c) ∈ (p s).edges := hq _ (by simp)
      have hc : g • c ∈ W := hW g (hKs hs ((p s).snd_mem_support_of_mem_edges he))
      obtain ⟨hb, hr⟩ := ih (fun e he => hq e (by simp [he])) hc
      refine ⟨hb, Reachable.trans (Adj.reachable ?_) hr⟩
      exact ⟨GraphAction.smul_adj g h, g⁻¹, s, hs, by
        change s(g⁻¹ • (g • a), g⁻¹ • (g • c)) ∈ _
        rwa [inv_smul_smul, inv_smul_smul]⟩
  have base (g : G) : T'.Reachable ⟨x, hx⟩ ⟨g • x, hW g (Or.inl rfl)⟩ := by
    have hg : g ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top g
    have step (g : G) {s : G} (hs : s ∈ S) : T'.Reachable ⟨g • x, hW g (Or.inl rfl)⟩
        ⟨(g * s) • x, hW _ (Or.inl rfl)⟩ := by
      obtain ⟨hb, hr⟩ := along hs g (p s) (fun _ h => h) (hW g (Or.inl rfl))
      convert hr using 2
      exact mul_smul _ _ _
    induction hg using Subgroup.closure_induction_right with
    | one => convert Reachable.refl _ using 2; exact one_smul G x
    | mul_right g _ s hs ih => exact ih.trans (step g hs)
    | mul_inv_cancel g _ s hs ih =>
      have h := step (g * s⁻¹) hs
      refine ih.trans ?_
      convert h.symm using 2
      rw [inv_mul_cancel_right]
  have reach (w : W) : T'.Reachable ⟨x, hx⟩ w := by
    obtain ⟨_, g, k, hk, rfl⟩ := w
    refine (base g).trans ?_
    rcases hk with rfl | hk
    · exact Reachable.refl _
    obtain ⟨s, hs, hk⟩ := Set.mem_iUnion₂.mp hk
    have hk' : k ∈ (p s).support := hk
    obtain ⟨_, hr⟩ := along hs g ((p s).takeUntil k hk')
      (fun e he => (p s).edges_takeUntil_subset_edges hk' he) (hW g (Or.inl rfl))
    exact hr
  have hc : T'.Connected :=
    (connected_iff _).mpr ⟨fun a b => (reach a).symm.trans (reach b), ⟨⟨x, hx⟩⟩⟩
  refine ⟨W, T', act, ⟨hc, ?_⟩, hx,
    fun a b h => h.1, ?_, ?_⟩
  · exact hT.isAcyclic.comap (⟨Subtype.val, fun h => h.1⟩ : T' →g T) Subtype.val_injective
  · have := hK.to_subtype
    refine Finite.of_surjective (fun k : K => (Quotient.mk'' ⟨k.val, by
      simpa using hW 1 k.property⟩ : orbitRel.Quotient G W)) fun ω => ?_
    induction ω using Quotient.inductionOn' with
    | h w =>
      obtain ⟨_, g, k, hk, rfl⟩ := w
      exact ⟨⟨k, hk⟩, Quotient.sound ⟨g⁻¹, Subtype.ext (inv_smul_smul g k)⟩⟩
  · let E : Set (Sym2 W) := (Sym2.map Subtype.val) ⁻¹' (⋃ s ∈ S, {e | e ∈ (p s).edges})
    have hE : E.Finite := (S.finite_toSet.biUnion fun s _ => List.finite_toSet _).preimage
      (Sym2.map.injective Subtype.val_injective).injOn
    have := (finite_darts_of_edges (K := T') hE).to_subtype
    refine Finite.of_surjective (fun d : {d : T'.Dart | s(d.fst, d.snd) ∈ E} =>
      (Quotient.mk'' d.val : orbitRel.Quotient G T'.Dart)) fun ω => ?_
    induction ω using Quotient.inductionOn' with
    | h d =>
      obtain ⟨g, s, hs, h⟩ := d.adj.2
      exact ⟨⟨g • d, Set.mem_iUnion₂.mpr ⟨s, hs, h⟩⟩, Quotient.sound ⟨g, rfl⟩⟩

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
