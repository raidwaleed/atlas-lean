/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Říha's cycle lemma

This file proves that a prescribed vertex of a finite 2-vertex-connected graph lies on a cycle
with another vertex having no neighbors outside that cycle.
-/

@[expose] public section

namespace SimpleGraph

private def Walk.outside {V : Type*} {G : SimpleGraph V} {x : V}
    (c : G.Walk x x) : Set V :=
  {v | v ∉ c.support}

private def Walk.componentVerts {V : Type*} {G : SimpleGraph V} {x : V}
    (c : G.Walk x x) (K : (G.induce c.outside).ConnectedComponent) : Set V :=
  Subtype.val '' K.supp

private theorem Walk.componentVerts_nonempty {V : Type*} {G : SimpleGraph V} {x : V}
    (c : G.Walk x x) (K : (G.induce c.outside).ConnectedComponent) :
    (c.componentVerts K).Nonempty := by
  obtain ⟨v, hv⟩ := K.nonempty_supp
  exact ⟨v, v, hv, rfl⟩

private theorem Walk.componentVerts_subset_outside {V : Type*} {G : SimpleGraph V} {x : V}
    (c : G.Walk x x) (K : (G.induce c.outside).ConnectedComponent) :
    c.componentVerts K ⊆ c.outside := by
  rintro _ ⟨v, _, rfl⟩
  exact v.property

private theorem Walk.exists_isPath_componentVerts
    {V : Type*} {G : SimpleGraph V} {x d e : V} (c : G.Walk x x)
    (K : (G.induce c.outside).ConnectedComponent) (hd : d ∈ c.componentVerts K)
    (he : e ∈ c.componentVerts K) :
    ∃ p : G.Walk d e, p.IsPath ∧ ∀ z ∈ p.support, z ∈ c.componentVerts K := by
  obtain ⟨d', hdK, rfl⟩ := hd
  obtain ⟨e', heK, rfl⟩ := he
  obtain ⟨p, hp⟩ := K.connected_toSimpleGraph.exists_isPath
    ⟨d', hdK⟩ ⟨e', heK⟩
  let f := (Embedding.induce c.outside).toHom.comp K.toSimpleGraph_hom
  let q : G.Walk (d' : V) (e' : V) := p.map f
  refine ⟨q, hp.map ?_, ?_⟩
  · intro u v huv
    exact Subtype.ext (Subtype.ext huv)
  · intro z hz
    change z ∈ (p.map f).support at hz
    rw [Walk.support_map] at hz
    obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
    exact ⟨z'.val, z'.property, rfl⟩

private theorem Walk.mem_componentVerts_of_adj {V : Type*} {G : SimpleGraph V} {x : V}
    (c : G.Walk x x) (K : (G.induce c.outside).ConnectedComponent) {v w : V}
    (hv : v ∈ c.componentVerts K) (hvw : G.Adj v w) (hw : w ∈ c.outside) :
    w ∈ c.componentVerts K := by
  obtain ⟨v', hv', rfl⟩ := hv
  let w' : c.outside := ⟨w, hw⟩
  have hadj : (G.induce c.outside).Adj v' w' := hvw
  exact ⟨w', K.mem_supp_of_adj_mem_supp hv' hadj, rfl⟩

/-- **Bound vertices of a closed walk.** Let $c$ be a closed walk in a simple graph $G$. A vertex
$y$ is bound to $c$ when $y$ lies on $c$ and every neighbor of $y$ in $G$ lies on $c$. -/
public def Walk.IsBoundVertex {V : Type*} {G : SimpleGraph V} {x : V}
    (c : G.Walk x x) (y : V) : Prop :=
  y ∈ c.support ∧ ∀ ⦃z⦄, G.Adj y z → z ∈ c.support

/-- **Characterization of bound vertices.** Let $c$ be a closed walk in a simple graph $G$. A
vertex $y$ is bound to $c$ if and only if $y$ lies on $c$ and every neighbor of $y$ in $G$ lies
on $c$. -/
public theorem Walk.isBoundVertex_iff {V : Type*} {G : SimpleGraph V} {x : V}
    (c : G.Walk x x) (y : V) :
    c.IsBoundVertex y ↔ y ∈ c.support ∧ ∀ ⦃z⦄, G.Adj y z → z ∈ c.support :=
  Iff.rfl

private theorem Walk.IsCycle.exists_boundVertex_of_outside_eq_empty
    {V : Type*} {G : SimpleGraph V} {x : V} {c : G.Walk x x} (hc : c.IsCycle)
    (hout : c.outside = ∅) : ∃ y, y ≠ x ∧ c.IsBoundVertex y := by
  have hall : ∀ z, z ∈ c.support := by
    intro z
    by_contra hz
    have : z ∈ c.outside := hz
    rw [hout] at this
    exact this
  refine ⟨c.snd, (c.adj_snd hc.not_nil).ne.symm, ?_, ?_⟩
  · exact List.mem_of_mem_tail (c.snd_mem_tail_support hc.not_nil)
  · intro z _
    exact hall z

private def rihaCandidate {V : Type*} (G : SimpleGraph V) (x : V) (n : ℕ) : Prop :=
  ∃ (c : G.Walk x x) (_hc : c.IsCycle)
    (K : (G.induce c.outside).ConnectedComponent), (c.componentVerts K).ncard = n

private def Walk.IsAttachment {V : Type*} {G : SimpleGraph V} {x : V}
    (c : G.Walk x x) (K : (G.induce c.outside).ConnectedComponent) (v : V) : Prop :=
  v ∈ c.support ∧ ∃ d ∈ c.componentVerts K, G.Adj v d

private theorem Walk.mem_componentVerts_of_adj_of_unique_attachment
    {V : Type*} {G : SimpleGraph V} {x a v w : V} (c : G.Walk x x)
    (K : (G.induce c.outside).ConnectedComponent)
    (hunique : ∀ b, c.IsAttachment K b → b = a) (hv : v ∈ c.componentVerts K)
    (hvw : G.Adj v w) (hwa : w ≠ a) : w ∈ c.componentVerts K := by
  by_cases hw : w ∈ c.support
  · have hatt : c.IsAttachment K w := ⟨hw, v, hv, hvw.symm⟩
    exact False.elim (hwa (hunique w hatt))
  · exact c.mem_componentVerts_of_adj K hv hvw hw

/-- A walk that starts in a set $S$ of vertices ends in $S$, provided every neighbor of a vertex
of $S$ lies in $S$. -/
private theorem Walk.mem_of_forall_adj_mem {V : Type*} {H : SimpleGraph V} {S : Set V} {u v : V}
    (hS : ∀ ⦃y z⦄, y ∈ S → H.Adj y z → z ∈ S) (p : H.Walk u v) (hu : u ∈ S) : v ∈ S := by
  exact p.reachable.mem_subgraphVerts (H := (⊤ : H.Subgraph).induce S)
    (fun y hy z hyz ↦ ⟨hy, hS hy hyz, Subgraph.top_adj.mpr hyz⟩) hu

private theorem Walk.end_mem_componentVerts_of_unique_attachment
    {V : Type*} {G : SimpleGraph V} {x a : V} (c : G.Walk x x)
    (K : (G.induce c.outside).ConnectedComponent)
    (hunique : ∀ b, c.IsAttachment K b → b = a)
    {d t : {v : V // v ∈ (↑({a} : Finset V) : Set V)ᶜ}}
    (p : (G.induce (↑({a} : Finset V) : Set V)ᶜ).Walk d t)
    (hd : (d : V) ∈ c.componentVerts K) : (t : V) ∈ c.componentVerts K := by
  refine p.mem_of_forall_adj_mem (S := Subtype.val ⁻¹' c.componentVerts K) (fun _ z hv h ↦ ?_) hd
  exact c.mem_componentVerts_of_adj_of_unique_attachment K hunique hv (induce_adj.mp h)
    (by simpa using z.property)

private theorem Walk.mem_componentVerts_of_adj_of_no_attachment
    {V : Type*} {G : SimpleGraph V} {x v w : V} (c : G.Walk x x)
    (K : (G.induce c.outside).ConnectedComponent)
    (hno : ∀ b, ¬c.IsAttachment K b) (hv : v ∈ c.componentVerts K)
    (hvw : G.Adj v w) : w ∈ c.componentVerts K := by
  by_cases hw : w ∈ c.support
  · exact False.elim (hno w ⟨hw, v, hv, hvw.symm⟩)
  · exact c.mem_componentVerts_of_adj K hv hvw hw

private theorem Walk.end_mem_componentVerts_of_no_attachment
    {V : Type*} {G : SimpleGraph V} {x d t : V} (c : G.Walk x x)
    (K : (G.induce c.outside).ConnectedComponent)
    (hno : ∀ b, ¬c.IsAttachment K b) (p : G.Walk d t)
    (hd : d ∈ c.componentVerts K) : t ∈ c.componentVerts K :=
  p.mem_of_forall_adj_mem (fun _ _ ↦ c.mem_componentVerts_of_adj_of_no_attachment K hno) hd

private theorem Connected.exists_cycle_attachment
    {V : Type*} {G : SimpleGraph V} {x : V} (hG : G.Connected) (c : G.Walk x x)
    (K : (G.induce c.outside).ConnectedComponent) : ∃ a, c.IsAttachment K a := by
  obtain ⟨d, hd⟩ := c.componentVerts_nonempty K
  by_contra! hno
  obtain ⟨p⟩ := hG d x
  have hx := c.end_mem_componentVerts_of_no_attachment K hno p hd
  exact (c.componentVerts_subset_outside K hx) c.start_mem_support

private theorem Walk.IsCycle.exists_mem_support_ne
    {V : Type*} {G : SimpleGraph V} {x : V} {c : G.Walk x x} (hc : c.IsCycle)
    (a : V) : ∃ t ∈ c.support, t ≠ a := by
  by_cases hax : a = x
  · refine ⟨c.snd, List.mem_of_mem_tail (c.snd_mem_tail_support hc.not_nil), ?_⟩
    exact hax ▸ (c.adj_snd hc.not_nil).ne.symm
  · exact ⟨x, c.start_mem_support, Ne.symm hax⟩

private theorem IsVertexConnected.exists_two_cycle_attachments
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsVertexConnected 2)
    {x : V} {c : G.Walk x x} (hc : c.IsCycle)
    (K : (G.induce c.outside).ConnectedComponent) :
    ∃ a, c.IsAttachment K a ∧ ∃ b, c.IsAttachment K b ∧ b ≠ a := by
  classical
  obtain ⟨a, ha⟩ := (hG.connected (by omega)).exists_cycle_attachment c K
  refine ⟨a, ha, ?_⟩
  by_contra! hunique
  obtain ⟨t, ht, hta⟩ := hc.exists_mem_support_ne a
  obtain ⟨d, hd⟩ := c.componentVerts_nonempty K
  have hda : d ≠ a := by
    intro h
    exact (c.componentVerts_subset_outside K hd) (h ▸ ha.1)
  let d' : {v : V // v ∈ (↑({a} : Finset V) : Set V)ᶜ} := ⟨d, by simpa⟩
  let t' : {v : V // v ∈ (↑({a} : Finset V) : Set V)ᶜ} := ⟨t, by simpa⟩
  obtain ⟨p⟩ := (hG.connected_compl_singleton (by omega) a) d' t'
  have htD := c.end_mem_componentVerts_of_unique_attachment K hunique p hd
  exact (c.componentVerts_subset_outside K htD) ht

private theorem Walk.IsCycle.exists_consecutive_arc
    {V : Type*} {G : SimpleGraph V} {x : V} {c : G.Walk x x} (hc : c.IsCycle)
    (P : V → Prop)
    (htwo : ∃ a ∈ c.support, ∃ b ∈ c.support, a ≠ b ∧ P a ∧ P b) :
    ∃ (a b : V) (p : G.Walk a b) (q : G.Walk b a),
      a ≠ b ∧ P a ∧ P b ∧ p.IsPath ∧ q.IsPath ∧
        (p.append q).IsCycle ∧ x ∈ q.support ∧
        (∀ z ∈ p.support, z ≠ a → z ≠ b → ¬P z) ∧
        (∀ z ∈ q.support, z ∈ c.support) ∧
        ∀ z ∈ c.support, z ∈ p.support ∨ z ∈ q.support := by
  classical
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀, hPa₀, hPb₀⟩ := htwo
  obtain ⟨a, haP, ha, hafirst⟩ := c.exists_mem_support_forall_mem_support_imp_eq
    {z ∈ c.support.toFinset | P z} ⟨a₀, by simp [ha₀, hPa₀]⟩
  obtain ⟨b₁, hb₁, hPb₁, hba₁⟩ : ∃ z ∈ c.support, P z ∧ z ≠ a := by
    by_cases h : a₀ = a
    · exact ⟨b₀, hb₀, hPb₀, h ▸ hab₀.symm⟩
    · exact ⟨a₀, ha₀, hPa₀, h⟩
  have hb₁r : b₁ ∈ (c.dropUntil a ha).support := by
    rw [← c.take_spec ha, Walk.mem_support_append_iff] at hb₁
    exact hb₁.resolve_left fun h ↦ hba₁ <| hafirst b₁
      (by simp [c.support_takeUntil_subset_support ha h, hPb₁]) h
  obtain ⟨b, hbP, hb, hbfirst⟩ :=
    (c.dropUntil a ha).exists_mem_support_forall_mem_support_imp_eq
      {z ∈ c.support.toFinset | P z ∧ z ≠ a} ⟨b₁, by simp [hb₁, hPb₁, hba₁, hb₁r]⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at haP hbP
  let p := (c.dropUntil a ha).takeUntil b hb
  let q := ((c.dropUntil a ha).dropUntil b hb).append (c.takeUntil a ha)
  have hpq : p.append q = c.rotate a ha := by
    simp only [p, q, Walk.append_assoc, Walk.take_spec, Walk.rotate]
  have hcycle : (p.append q).IsCycle := hpq ▸ hc.rotate ha
  have hsupport (z : V) : z ∈ c.support ↔ z ∈ p.support ∨ z ∈ q.support := by
    rw [← Walk.mem_support_append_iff, hpq, Walk.mem_support_rotate_iff]
  refine ⟨a, b, p, q, hbP.2.2.symm, haP.2, hbP.2.1,
    hcycle.isPath_of_append_left (Walk.not_nil_of_ne hbP.2.2),
    hcycle.isPath_of_append_right (Walk.not_nil_of_ne hbP.2.2.symm), hcycle,
    (Walk.mem_support_append_iff _ _).mpr (Or.inl (Walk.end_mem_support _)), ?_,
    fun z hz ↦ (hsupport z).mpr (Or.inr hz), fun z ↦ (hsupport z).mp⟩
  intro z hz hza hzb hPz
  exact hzb (hbfirst z (by simp [(hsupport z).mpr (Or.inl hz), hPz, hza]) hz)

private theorem IsVertexConnected.exists_bound_or_smaller_component
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsVertexConnected 2)
    {x : V} {c : G.Walk x x} (hc : c.IsCycle)
    (K : (G.induce c.outside).ConnectedComponent) :
    ∃ (c' : G.Walk x x) (_hc' : c'.IsCycle) (y : V), y ∈ c'.support ∧ y ≠ x ∧
        (c'.IsBoundVertex y ∨
          ∃ L : (G.induce c'.outside).ConnectedComponent,
            c'.componentVerts L ⊂ c.componentVerts K) := by
  classical
  have htwo := hG.exists_two_cycle_attachments hc K
  have htwo' :
      ∃ a ∈ c.support, ∃ b ∈ c.support,
        a ≠ b ∧ c.IsAttachment K a ∧ c.IsAttachment K b := by
    obtain ⟨a, ha, b, hb, hba⟩ := htwo
    exact ⟨a, ha.1, b, hb.1, Ne.symm hba, ha, hb⟩
  obtain ⟨a, b, p, q, hab, ha, hb, hp, hq, hpq, hxq, hno, hqsub, hcover⟩ :=
    hc.exists_consecutive_arc (fun z ↦ c.IsAttachment K z) htwo'
  obtain ⟨d, hdK, had⟩ := ha.2
  obtain ⟨e, heK, hbe⟩ := hb.2
  obtain ⟨r, hr, hrK⟩ := c.exists_isPath_componentVerts K hdK heK
  have hadnot : a ∉ r.support := by
    intro har
    exact (c.componentVerts_subset_outside K (hrK a har)) ha.1
  have hbenot : b ∉ r.support := by
    intro hbr
    exact (c.componentVerts_subset_outside K (hrK b hbr)) hb.1
  let s : G.Walk a e := Walk.cons had r
  have hs : s.IsPath := hr.cons hadnot
  have hbnot : b ∉ s.support := by
    intro hbs
    simp only [s, Walk.support_cons, List.mem_cons] at hbs
    rcases hbs with hba | hbr
    · exact hab hba.symm
    · exact hbenot hbr
  let dpath : G.Walk a b := s.concat hbe.symm
  have hdpath : dpath.IsPath := hs.concat hbnot hbe.symm
  have hdpath_length : 1 < dpath.length := by
    simp only [dpath, s, Walk.length_concat, Walk.length_cons]
    omega
  have hbnotq : b ∉ q.support.tail := by
    have hn := hq.support_nodup
    rw [← q.cons_tail_support] at hn
    exact (List.nodup_cons.mp hn).1
  have hdisjoint : dpath.support.tail.Disjoint q.support.tail := by
    rw [List.disjoint_left]
    intro z hzd hzq
    have hzd' : z ∈ r.support ∨ z = b := by
      have hsupp : dpath.support.tail = r.support ++ [b] := by
        simp [dpath, s]
      rw [hsupp, List.mem_append, List.mem_singleton] at hzd
      exact hzd
    rcases hzd' with hzr | rfl
    · have hzK := hrK z hzr
      have hzc := hqsub z (List.mem_of_mem_tail hzq)
      exact (c.componentVerts_subset_outside K hzK) hzc
    · exact hbnotq hzq
  let c₁ : G.Walk a a := dpath.append q
  have hc₁ : c₁.IsCycle := hdpath.isCycle_append hq hdisjoint (Or.inl hdpath_length)
  have hxc₁ : x ∈ c₁.support := by
    change x ∈ (dpath.append q).support
    rw [Walk.mem_support_append_iff]
    exact Or.inr hxq
  have hdc₁ : d ∈ c₁.support := by
    change d ∈ (dpath.append q).support
    rw [Walk.mem_support_append_iff]
    apply Or.inl
    have hds : d ∈ s.support := by
      change d ∈ (Walk.cons had r).support
      simp only [Walk.support_cons, List.mem_cons]
      exact Or.inr r.start_mem_support
    change d ∈ (s.concat hbe.symm).support
    rw [Walk.support_concat, List.mem_append]
    exact Or.inl hds
  let c' : G.Walk x x := c₁.rotate x hxc₁
  have hc' : c'.IsCycle := hc₁.rotate hxc₁
  have hdc' : d ∈ c'.support :=
    (Walk.mem_support_rotate_iff c₁ x hxc₁).mpr hdc₁
  have hdx : d ≠ x := by
    intro hdx
    exact (c.componentVerts_subset_outside K hdK) (hdx ▸ c.start_mem_support)
  refine ⟨c', hc', d, hdc', hdx, ?_⟩
  by_cases hbound : c'.IsBoundVertex d
  · exact Or.inl hbound
  · right
    have hnotall : ¬∀ z, G.Adj d z → z ∈ c'.support := by
      intro hall
      exact hbound ⟨hdc', hall⟩
    push Not at hnotall
    obtain ⟨z, hdz, hzout⟩ := hnotall
    have hac' : a ∈ c'.support := by
      apply (Walk.mem_support_rotate_iff c₁ x hxc₁).mpr
      change a ∈ (dpath.append q).support
      rw [Walk.mem_support_append_iff]
      exact Or.inl dpath.start_mem_support
    have hbc' : b ∈ c'.support := by
      apply (Walk.mem_support_rotate_iff c₁ x hxc₁).mpr
      change b ∈ (dpath.append q).support
      rw [Walk.mem_support_append_iff]
      exact Or.inl dpath.end_mem_support
    have hclosed {v w : V} (hv : v ∈ c.componentVerts K) (hvw : G.Adj v w)
        (hw : w ∈ c'.outside) : w ∈ c.componentVerts K := by
      by_cases hwc : w ∈ c.support
      · rcases hcover w hwc with hwp | hwq
        · have hwa : w ≠ a := fun hwa ↦ hw (hwa ▸ hac')
          have hwb : w ≠ b := fun hwb ↦ hw (hwb ▸ hbc')
          exact False.elim (hno w hwp hwa hwb ⟨hwc, v, hv, hvw.symm⟩)
        · exact False.elim (hw (by
            apply (Walk.mem_support_rotate_iff c₁ x hxc₁).mpr
            change w ∈ (dpath.append q).support
            rw [Walk.mem_support_append_iff]
            exact Or.inr hwq))
      · exact c.mem_componentVerts_of_adj K hv hvw hwc
    have hzK : z ∈ c.componentVerts K := hclosed hdK hdz hzout
    let z' : c'.outside := ⟨z, hzout⟩
    let L := (G.induce c'.outside).connectedComponentMk z'
    have hsubset : c'.componentVerts L ⊆ c.componentVerts K := by
      rintro w ⟨w', hwL, rfl⟩
      have hzL : z' ∈ L.supp := ConnectedComponent.connectedComponentMk_mem
      obtain ⟨walk⟩ := L.reachable_of_mem_supp hzL hwL
      exact walk.mem_of_forall_adj_mem (S := Subtype.val ⁻¹' c.componentVerts K)
        (fun _ t hu hadj ↦ hclosed hu (induce_adj.mp hadj) t.property) hzK
    refine ⟨L, (Set.ssubset_iff_of_subset hsubset).mpr ⟨d, hdK, ?_⟩⟩
    intro hdL
    exact (c'.componentVerts_subset_outside L hdL) hdc'

/-- **Říha's cycle lemma.** Let $G$ be a finite $2$-vertex-connected simple graph. Then for
every vertex $x$ of $G$ there is a cycle $c$ through $x$ and a vertex $y \ne x$ that is bound
to $c$: $y$ lies on $c$ and every neighbor of $y$ in $G$ lies on $c$. -/
public theorem IsVertexConnected.exists_cycle_bound_vertex
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsVertexConnected 2) (x : V) :
    ∃ c : G.Walk x x, c.IsCycle ∧ ∃ y, y ≠ x ∧ c.IsBoundVertex y := by
  classical
  obtain ⟨c₀, hc₀⟩ := hG.exists_cycle_through x
  by_cases hout : c₀.outside = ∅
  · obtain ⟨y, hyx, hy⟩ := hc₀.exists_boundVertex_of_outside_eq_empty hout
    exact ⟨c₀, hc₀, y, hyx, hy⟩
  have houtne : c₀.outside.Nonempty := Set.nonempty_iff_ne_empty.mpr hout
  let z₀ : c₀.outside := ⟨houtne.choose, houtne.choose_spec⟩
  let K₀ := (G.induce c₀.outside).connectedComponentMk z₀
  have hex : ∃ n, rihaCandidate G x n := by
    refine ⟨(c₀.componentVerts K₀).ncard, c₀, hc₀, K₀, rfl⟩
  obtain ⟨c, hc, K, hcard⟩ := Nat.find_spec hex
  obtain ⟨c', hc', y, hyc', hyx, hbound | ⟨L, hsmaller⟩⟩ :=
    hG.exists_bound_or_smaller_component hc K
  · exact ⟨c', hc', y, hyx, hbound⟩
  · have hcand : rihaCandidate G x (c'.componentVerts L).ncard :=
      ⟨c', hc', L, rfl⟩
    have hlt : (c'.componentVerts L).ncard < Nat.find hex := by
      have := Set.ncard_lt_ncard hsmaller
      omega
    exact False.elim (Nat.find_min hex hlt hcand)

end SimpleGraph
