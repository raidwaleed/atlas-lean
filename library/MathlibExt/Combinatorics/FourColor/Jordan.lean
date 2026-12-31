/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/jordan.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Walkup

/-!
# The Jordan property of planar hypermaps

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`jordan.v`).

A planar hypermap has no Moebius path (`Hypermap.planar_Jordan`). The proof follows Gonthier: in
a minimal counterexample every dart lies on the Moebius path, and Walkup transforms at the first
three darts of the path produce a smaller planar counterexample, except in a three-dart map of
genus one.

## Main results

* `Hypermap.planar_Jordan`: planar hypermaps have the Jordan property.

## References

* math-comp/fourcolor, `theories/proof/jordan.v`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-! ### Lists -/

section Lists

variable {α β : Type*}

lemma mem2_cons_iff {c a b : α} {l : List α} :
    Mem2 (c :: l) a b ↔ (a = c ∧ b ∈ c :: l) ∨ Mem2 l a b := by
  constructor
  · rintro ⟨l₁, l₂, h, hb⟩
    cases l₁ with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact Or.inl ⟨rfl, hb⟩
    | cons d l₁ =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact Or.inr ⟨l₁, l₂, rfl, hb⟩
  · rintro (⟨rfl, hb⟩ | ⟨l₁, l₂, rfl, hb⟩)
    · exact ⟨[], l, rfl, hb⟩
    · exact ⟨c :: l₁, l₂, rfl, hb⟩

lemma Mem2.mem_left {a b : α} {l : List α} (h : Mem2 l a b) : a ∈ l := by
  obtain ⟨l₁, l₂, rfl, _⟩ := h
  simp

lemma Mem2.mem_right {a b : α} {l : List α} (h : Mem2 l a b) : b ∈ l := by
  obtain ⟨l₁, l₂, rfl, hb⟩ := h
  exact List.mem_append_right _ hb

lemma mem2_head_of_mem {a b : α} {l : List α} (h : b ∈ a :: l) : Mem2 (a :: l) a b :=
  ⟨[], l, rfl, h⟩

lemma mem2_map_iff {f : α → β} (hf : Function.Injective f) {l : List α} {a b : α} :
    Mem2 (l.map f) (f a) (f b) ↔ Mem2 l a b := by
  constructor
  · rintro ⟨L₁, L₂, h, hb⟩
    obtain ⟨l₁, l₂, rfl, rfl, h₂⟩ := List.map_eq_append_iff.mp h
    obtain ⟨a', l₂', rfl, ha, rfl⟩ := List.map_eq_cons_iff.mp h₂
    obtain rfl := hf ha
    refine ⟨l₁, l₂', rfl, ?_⟩
    rw [← List.map_cons] at hb
    obtain ⟨b', hb', hbb⟩ := List.mem_map.mp hb
    rwa [← hf hbb]
  · rintro ⟨l₁, l₂, rfl, hb⟩
    exact ⟨l₁.map f, l₂.map f, by simp, by
      rw [← List.map_cons]
      exact List.mem_map_of_mem hb⟩

/-- Lifting a chain along a map, with a side condition on the targets of the steps. -/
lemma isChain_of_map (f : β → α) {R : α → α → Prop} {S : β → β → Prop} {P : β → Prop}
    (hRS : ∀ a b, R (f a) (f b) → P b → S a b) :
    ∀ q : List β, List.IsChain R (q.map f) → (∀ b ∈ q.tail, P b) → List.IsChain S q
  | [], _, _ => List.IsChain.nil
  | [a], _, _ => List.IsChain.singleton a
  | a :: b :: q, hc, hP => by
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons] at hc
    rw [List.isChain_cons_cons]
    refine ⟨hRS a b hc.1 (hP b (by simp)), isChain_of_map f hRS (b :: q) hc.2 ?_⟩
    intro c hc'
    exact hP c (by simp only [List.tail_cons] at hc' ⊢; exact List.mem_cons_of_mem _ hc')

/-- Each step of a chain lands in the tail of the list. -/
lemma isChain_mem_tail {S : α → α → Prop} :
    ∀ (a : α) (l : List α), List.IsChain S (a :: l) →
      List.IsChain (fun u v => S u v ∧ v ∈ l) (a :: l)
  | a, [], _ => List.IsChain.singleton a
  | a, b :: l, h => by
    rw [List.isChain_cons_cons] at h ⊢
    refine ⟨⟨h.1, List.mem_cons_self⟩, ?_⟩
    exact (isChain_mem_tail b l h.2).imp fun u v huv => ⟨huv.1, List.mem_cons_of_mem _ huv.2⟩

end Lists

namespace Hypermap

variable (G : Hypermap)

/-- A Moebius path in a hypermap `W`, read through an injection of its darts. -/
lemma moebiusPath_of_map {W : Hypermap} (ι : W.Dart → G.Dart) (hι : Function.Injective ι)
    {u : W.Dart} {q : List W.Dart} {x : G.Dart} {p : List G.Dart} (hq : (u :: q).map ι = x :: p)
    (hnd : (x :: p).Nodup) (hc : List.IsChain W.clink (u :: q)) (t : W.Dart)
    (ht : ι (W.node t) = (x :: p).getLast (List.cons_ne_nil x p))
    (hm : Mem2 p (ι t) (ι (W.node u))) : W.MoebiusPath (u :: q) := by
  obtain ⟨rfl, rfl⟩ := List.cons.inj hq
  refine ⟨(List.nodup_map_iff hι).mp hnd, hc, ?_⟩
  have hlast : W.node t = (u :: q).getLast (List.cons_ne_nil u q) := by
    apply hι
    rw [ht]
    exact List.getLast_map (f := ι) (l := u :: q) (List.cons_ne_nil _ _)
  rw [← hlast, nodePerm_symm_apply, face_edge_node]
  exact (mem2_map_iff hι).mp hm

/-- Lifting a list to a hypermap `W` whose darts inject into those of `G`, and building a
Moebius path there. -/
lemma exists_moebiusPath_of_lift {W : Hypermap} (ι : W.Dart → G.Dart)
    (hι : Function.Injective ι) (w : G.Dart) (hr : ∀ a, a ≠ w → ∃ u, ι u = a)
    {R : G.Dart → G.Dart → Prop} {x : G.Dart} {p : List G.Dart} (hav : ∀ a ∈ x :: p, a ≠ w)
    (hnd : (x :: p).Nodup) (hch : List.IsChain R (x :: p))
    (hcl : ∀ a b : W.Dart, R (ι a) (ι b) → W.clink a b) (t : W.Dart)
    (ht : ι (W.node t) = (x :: p).getLast (List.cons_ne_nil x p))
    (hm : ∀ u, ι u = x → Mem2 p (ι t) (ι (W.node u))) : ∃ q, W.MoebiusPath q := by
  classical
  let lift : ∀ a, a ≠ w → W.Dart := fun a h => Classical.choose (hr a h)
  have hlift : ∀ a h, ι (lift a h) = a := fun a h => Classical.choose_spec (hr a h)
  let q := (x :: p).pmap lift hav
  have hq : q.map ι = x :: p := by
    simp [q, List.map_pmap, hlift]
  obtain ⟨u, q', hq'⟩ : ∃ u q', q = u :: q' := by
    cases h : q with
    | nil => simp [h] at hq
    | cons u q' => exact ⟨u, q', rfl⟩
  rw [hq'] at hq
  have hu : ι u = x := (List.cons.inj hq).1
  have hc : List.IsChain W.clink (u :: q') := by
    have : List.IsChain R ((u :: q').map ι) := by rw [hq]; exact hch
    rw [List.isChain_map] at this
    exact this.imp fun a b h => hcl a b h
  exact ⟨_, moebiusPath_of_map G ι hι hq hnd hc t ht (hm u hu)⟩

section WalkupClink

variable {G} {z : G.Dart}

lemma WalkupN_face_val (u : (G.WalkupN z).Dart) :
    ((G.WalkupN z).face u : G.Dart) = if G.face u = z then G.face z else G.face u :=
  Equiv.Perm.deletePoint_apply G.permN.nodePerm z u

lemma WalkupN_node_val (u : (G.WalkupN z).Dart) : ((G.WalkupN z).node u : G.Dart) =
    Equiv.swap z (G.edgePerm.symm z) (G.node (Equiv.swap z (G.face z) u)) := by
  have h := WalkupE_edge_val G.permN z u
  rw [permN_facePerm] at h
  exact h

lemma WalkupF_node_val (u : (G.WalkupF z).Dart) :
    ((G.WalkupF z).node u : G.Dart) = if G.node u = z then G.node z else G.node u :=
  Equiv.Perm.deletePoint_apply G.permF.facePerm z u

lemma WalkupF_face_val (u : (G.WalkupF z).Dart) : ((G.WalkupF z).face u : G.Dart) =
    Equiv.swap z (G.nodePerm.symm z) (G.face (Equiv.swap z (G.edge z) u)) := by
  have h := WalkupE_edge_val G.permF z u
  rw [permF_facePerm] at h
  exact h

lemma WalkupE_clink {a b : (G.WalkupE z).Dart} (h : G.clink a b) : (G.WalkupE z).clink a b := by
  rcases h with h | h
  · left
    apply Subtype.ext
    rw [WalkupE_node_val, ← h]
    simp [a.2]
  · right
    apply Subtype.ext
    rw [WalkupE_face_val, h]
    simp [b.2]

lemma WalkupN_clink {a b : (G.WalkupN z).Dart} (h : G.clink a b) (hb : (b : G.Dart) ≠ G.face z) :
    (G.WalkupN z).clink a b := by
  rcases h with h | h
  · left
    apply Subtype.ext
    rw [WalkupN_node_val, Equiv.swap_apply_of_ne_of_ne b.2 hb, ← h]
    refine (Equiv.swap_apply_of_ne_of_ne a.2 ?_).symm
    intro ha
    apply hb
    have : G.edge a = z := by rw [ha]; exact Equiv.apply_symm_apply G.edgePerm z
    rw [h] at this
    exact (G.face_edge_node b).symm.trans (congrArg G.face this)
  · right
    apply Subtype.ext
    rw [WalkupN_face_val, h]
    simp [b.2]

lemma WalkupF_clink {a b : (G.WalkupF z).Dart} (h : G.clink a b)
    (hb : (b : G.Dart) ≠ G.face (G.edge z)) : (G.WalkupF z).clink a b := by
  rcases h with h | h
  · left
    apply Subtype.ext
    rw [WalkupF_node_val, ← h]
    simp [a.2]
  · right
    apply Subtype.ext
    have ha : (a : G.Dart) ≠ G.edge z := fun e => hb (by rw [← h, e])
    rw [WalkupF_face_val, Equiv.swap_apply_of_ne_of_ne a.2 ha, h]
    refine Equiv.swap_apply_of_ne_of_ne b.2 ?_
    rw [nodePerm_symm_apply]
    exact hb

/-- For darts `a` and `b` surviving deletion of `z`, `face a = z` and `z = node b`
give a `clink` from `a` to `b` in `WalkupF z`. -/
private lemma WalkupF_clink_of_face_node {a b : (G.WalkupF z).Dart} (ha : G.face a = z)
    (hb : z = G.node b) : (G.WalkupF z).clink a b := by
  right
  apply Subtype.ext
  have hfe : G.face (G.edge z) = (b : G.Dart) := by
    rw [← nodePerm_symm_apply, Equiv.symm_apply_eq]
    exact hb
  have hne : (a : G.Dart) ≠ G.edge z := by
    intro e
    rw [← e, ha] at hfe
    exact b.2 hfe.symm
  rw [WalkupF_face_val, Equiv.swap_apply_of_ne_of_ne a.2 hne, ha, Equiv.swap_apply_left,
    nodePerm_symm_apply, hfe]

end WalkupClink

private lemma ite_ne {a b c d : G.Dart} (h : ¬ c = d) : (if c = d then a else b) = b := by
  simp [h]

/-- A dart of a list other than `w` lifts to a dart of a Walkup transform at `w`. -/
private lemma lift_ne {w a : G.Dart} {l : List G.Dart} (hw : w ∉ l) (ha : a ∈ l) : a ≠ w :=
  fun e => hw (e ▸ ha)

/-- The three-dart map with `face x = y`, `face y = z`, `node x = y`, `node y = z` has genus
one. -/
private lemma not_planar_three {x y z : G.Dart} (hall : ∀ w, w = x ∨ w = y ∨ w = z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hfx : G.face x = y) (hfy : G.face y = z)
    (hnx : G.node x = y) (hny : G.node y = z) : ¬ G.Planar := by
  have hfz : G.face z = x := by
    rcases hall (G.face z) with h | h | h
    · exact h
    · exact absurd (G.face_injective (h.trans hfx.symm)) (Ne.symm hxz)
    · exact absurd (G.face_injective (h.trans hfy.symm)) (Ne.symm hyz)
  have hnz : G.node z = x := by
    rcases hall (G.node z) with h | h | h
    · exact h
    · exact absurd (G.node_injective (h.trans hnx.symm)) (Ne.symm hxz)
    · exact absurd (G.node_injective (h.trans hny.symm)) (Ne.symm hyz)
  have hex : G.edge x = y := by
    have key := G.node_face_edge x
    rcases hall (G.edge x) with h | h | h
    · rw [h, hfx, hny] at key; exact absurd key.symm hxz
    · exact h
    · rw [h, hfz, hnx] at key; exact absurd key.symm hxy
  have hey : G.edge y = z := by
    have key := G.node_face_edge y
    rcases hall (G.edge y) with h | h | h
    · rw [h, hfx, hny] at key; exact absurd key (Ne.symm hyz)
    · rw [h, hfy, hnz] at key; exact absurd key hxy
    · exact h
  -- each permutation has a single orbit
  have one : ∀ σ : Equiv.Perm G.Dart, σ x = y → σ y = z → numOrbits σ = 1 := by
    intro σ h1 h2
    rw [numOrbits, Nat.card_eq_one_iff_exists]
    refine ⟨⟦x⟧, fun q => Quotient.inductionOn q fun w => Quotient.sound ?_⟩
    change σ.SameCycle w x
    rcases hall w with rfl | rfl | rfl
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨-1, by simp [← h1]⟩
    · exact ⟨-2, by
        rw [show (-2 : ℤ) = -1 + -1 by norm_num, zpow_add, Equiv.Perm.mul_apply]
        simp [← h2, ← h1]⟩
  have hE := one G.edgePerm hex hey
  have hN := one G.nodePerm hnx hny
  have hF := one G.facePerm hfx hfy
  have hC : G.numComponents = 1 := by
    rw [numComponents, Nat.card_eq_one_iff_exists]
    refine ⟨⟦x⟧, fun q => Quotient.inductionOn q fun w => Quotient.sound ?_⟩
    change Relation.EqvGen G.glink w x
    have hfxg : Relation.EqvGen G.glink x y := Relation.EqvGen.rel _ _ (Or.inr (Or.inr hfx))
    have hfyg : Relation.EqvGen G.glink y z := Relation.EqvGen.rel _ _ (Or.inr (Or.inr hfy))
    rcases hall w with rfl | rfl | rfl
    · exact Relation.EqvGen.refl _
    · exact hfxg.symm
    · exact (hfxg.trans _ _ _ hfyg).symm
  have hcard : Fintype.card G.Dart = 3 := by
    have : (Finset.univ : Finset G.Dart) = {x, y, z} := by
      ext w
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hall w
    rw [← Finset.card_univ, this, Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_pair hyz]
  rw [planar_iff_eulerLhs_eq, eulerLhs, eulerRhs, hE, hN, hF, hC, hcard]
  omega

/-- The data of a Moebius path `x :: y :: z :: p2` in a minimal planar counterexample, with the
facts about it used in each step of Gonthier's proof of `planar_Jordan`. -/
private structure JordanData (G : Hypermap) where
  x : G.Dart
  y : G.Dart
  z : G.Dart
  p2 : List G.Dart
  t : G.Dart
  L : G.Dart
  hL : L = (x :: y :: z :: p2).getLast (List.cons_ne_nil _ _)
  hnd : (x :: y :: z :: p2).Nodup
  hnt : G.node t = L
  hm : Mem2 (y :: z :: p2) t (G.node x)
  hE : ∀ w q, ¬ (G.WalkupE w).MoebiusPath q
  hN : ∀ w q, ¬ (G.WalkupN w).MoebiusPath q
  hF : ∀ w q, ¬ (G.WalkupF w).MoebiusPath q
  hall : ∀ w, w ∈ x :: y :: z :: p2
  hxy : x ≠ y
  hxt : x ≠ t
  hxz : x ≠ z
  hyz : y ≠ z
  hLx : L ≠ x
  hLy : L ≠ y
  hcxy : G.clink x y
  hchyzp : List.IsChain G.clink (y :: z :: p2)

namespace JordanData

variable {G}

/-- In the counterexample `d`, any dart on the path with `y` skipped differs from `y`. -/
private lemma avoid_y (d : JordanData G) (a : G.Dart) (ha : a ∈ d.x :: d.z :: d.p2) : a ≠ d.y := by
  intro e
  subst a
  exact d.hnd.tail.notMem (List.mem_of_ne_of_mem d.hxy.symm ha)

/-- Skipping `y` in the counterexample `d` preserves the absence of repeated darts. -/
private lemma nodup_skip_y (d : JordanData G) : (d.x :: d.z :: d.p2).Nodup :=
  d.hnd.sublist ((List.sublist_cons_self d.y _).cons_cons d.x)

/-- After skipping `y` in the counterexample `d`, each step is either `x` to `z` or
an original link landing in `p2`. -/
private lemma chain_skip_y (d : JordanData G) :
    List.IsChain (fun a b => (a = d.x ∧ b = d.z) ∨ (G.clink a b ∧ b ∈ d.p2))
      (d.x :: d.z :: d.p2) := by
  rw [List.isChain_cons_cons]
  exact ⟨Or.inl ⟨rfl, rfl⟩, (isChain_mem_tail d.z d.p2 d.hchyzp.tail).imp fun _ _ h => Or.inr h⟩

/-- Step 3 of `planar_Jordan`: in the counterexample `d`, `face x = y`. -/
private lemma face_x (d : JordanData G) : G.face d.x = d.y := by
  rcases d.hcxy with hny | h
  · exfalso
    obtain ⟨q, hq⟩ := G.exists_moebiusPath_of_lift (W := G.WalkupE d.x) Subtype.val
      (@Subtype.ext _ _) d.x (fun a h => ⟨⟨a, h⟩, rfl⟩) (fun _ ha => lift_ne G d.hnd.notMem ha)
      d.hnd.tail d.hchyzp (fun _ _ h => WalkupE_clink h) ⟨d.t, d.hxt.symm⟩
      (by rw [WalkupE_node_val, d.hnt, ite_ne G d.hLx]; exact d.hL)
      (fun u hu => by
        rw [WalkupE_node_val, hu, ← hny]
        simp only [↓reduceIte]
        rcases mem2_cons_iff.mp d.hm with ⟨hty, -⟩ | h
        · exact absurd (by rw [← d.hnt, hty, ← hny]) d.hLx
        · exact h)
    exact d.hE d.x q hq
  · exact h

/-- Step 4 of `planar_Jordan`: in the counterexample `d`, `face x = y` forces `face y = z`. -/
private lemma face_y (d : JordanData G) (hfx : G.face d.x = d.y) : G.face d.y = d.z := by
  rcases d.hchyzp.rel with hnz | h
  · exfalso
    have hnxy : G.node d.x ≠ d.y := fun e => d.hxz (G.node_injective (e.trans hnz))
    have hzfe : G.face (G.edge d.y) = d.z := by rw [hnz, G.face_edge_node]
    -- If the deleted dart was `t`, its predecessor `z` now maps to the last dart.
    obtain ⟨v, hv, hm⟩ : ∃ v : (G.WalkupF d.y).Dart, ((G.WalkupF d.y).node v : G.Dart) = d.L ∧
        Mem2 (d.z :: d.p2) (v : G.Dart) (G.node d.x) := by
      rcases mem2_cons_iff.mp d.hm with ⟨hty, hmem⟩ | hm
      · refine ⟨⟨d.z, d.hyz.symm⟩, ?_, mem2_head_of_mem (List.mem_of_ne_of_mem hnxy hmem)⟩
        rw [WalkupF_node_val]
        simp only [← hnz, ↓reduceIte]
        rw [← hty, d.hnt]
      · refine ⟨⟨d.t, lift_ne G d.hnd.tail.notMem hm.mem_left⟩, ?_, hm⟩
        rw [WalkupF_node_val, d.hnt, ite_ne G d.hLy]
    obtain ⟨q, hq⟩ := G.exists_moebiusPath_of_lift (W := G.WalkupF d.y) Subtype.val
      (@Subtype.ext _ _) d.y (fun a h => ⟨⟨a, h⟩, rfl⟩) d.avoid_y d.nodup_skip_y d.chain_skip_y
      (by
        rintro a b (⟨ha, hb⟩ | ⟨hc, hb⟩)
        · exact WalkupF_clink_of_face_node (by rw [ha, hfx]) (by rw [hb, ← hnz])
        · exact WalkupF_clink hc (by rw [hzfe]; exact lift_ne G d.hnd.tail.tail.notMem hb))
      v (hv.trans d.hL) (fun u hu => by rw [WalkupF_node_val, hu, ite_ne G hnxy]; exact hm)
    exact d.hF d.y q hq
  · exact h

/-- Step 5 of `planar_Jordan`: in the counterexample `d`, `face x = y` and `face y = z`
force `t = y`. -/
private lemma t_eq (d : JordanData G) (hfx : G.face d.x = d.y) (hfy : G.face d.y = d.z) :
    d.t = d.y := by
  by_contra hty
  have hm := (mem2_cons_iff.mp d.hm).resolve_left fun h => hty h.1
  have hnxy := lift_ne G d.hnd.tail.notMem hm.mem_right
  obtain ⟨q, hq⟩ := G.exists_moebiusPath_of_lift (W := G.WalkupE d.y) Subtype.val
    (@Subtype.ext _ _) d.y (fun a h => ⟨⟨a, h⟩, rfl⟩) d.avoid_y d.nodup_skip_y d.chain_skip_y
    (by
      rintro a b (⟨ha, hb⟩ | ⟨hc, -⟩)
      · right
        apply Subtype.ext
        rw [WalkupE_face_val, ha, hfx, hfy, hb]
        simp
      · exact WalkupE_clink hc)
    ⟨d.t, hty⟩ (by rw [WalkupE_node_val, d.hnt, ite_ne G d.hLy]; exact d.hL)
    (fun u hu => by rw [WalkupE_node_val, hu, ite_ne G hnxy]; exact hm)
  exact d.hE d.y q hq

/-- Step 6 of `planar_Jordan`: in the counterexample `d`, `face x = y`, `face y = z` and
`t = y` force `node x = y`. -/
private lemma node_x (d : JordanData G) (hfx : G.face d.x = d.y) (hfy : G.face d.y = d.z)
    (hty : d.t = d.y) : G.node d.x = d.y := by
  have hny : G.node d.y = d.L := by rw [← hty]; exact d.hnt
  by_contra hnxy
  have hny_ne : G.node d.y ≠ d.y := by rw [hny]; exact d.hLy
  have hne_inv : ∀ w, w ≠ G.face d.y → G.node w ≠ G.edgePerm.symm d.y := by
    intro w hw e
    apply hw
    have : G.edge (G.node w) = d.y := by rw [e]; exact Equiv.apply_symm_apply G.edgePerm d.y
    rw [← this, G.face_edge_node]
  obtain ⟨q, hq⟩ := G.exists_moebiusPath_of_lift (W := G.WalkupN d.y) Subtype.val
    (@Subtype.ext _ _) d.y (fun a h => ⟨⟨a, h⟩, rfl⟩) d.avoid_y d.nodup_skip_y d.chain_skip_y
    (by
      rintro a b (⟨ha, hb⟩ | ⟨hc, hb⟩)
      · right
        apply Subtype.ext
        rw [WalkupN_face_val, ha, hfx, hfy, hb]
        simp
      · exact WalkupN_clink hc (by rw [hfy]; exact lift_ne G d.hnd.tail.tail.notMem hb))
    ⟨d.z, d.hyz.symm⟩
    (by
      rw [WalkupN_node_val]
      change Equiv.swap d.y (G.edgePerm.symm d.y) (G.node (Equiv.swap d.y (G.face d.y) d.z)) = _
      rw [hfy, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hny_ne
        (hne_inv d.y (by rw [hfy]; exact d.hyz)), hny]
      exact d.hL)
    (fun u hu => by
      rw [WalkupN_node_val, hu, hfy, Equiv.swap_apply_of_ne_of_ne d.hxy d.hxz,
        Equiv.swap_apply_of_ne_of_ne hnxy (hne_inv d.x (by rw [hfy]; exact d.hxz))]
      exact mem2_head_of_mem (List.mem_of_ne_of_mem hnxy d.hm.mem_right))
  exact d.hN d.y q hq

/-- Steps 7-9 of `planar_Jordan`: a planar counterexample `d` with `face x = y`, `face y = z`,
`t = y` and `node x = y` is impossible, by genus in the three-dart case or by deleting `z`. -/
private lemma false (d : JordanData G) (hpl : G.Planar) (hfx : G.face d.x = d.y)
    (hfy : G.face d.y = d.z) (hty : d.t = d.y) (hnx : G.node d.x = d.y) : False := by
  have hny : G.node d.y = d.L := by rw [← hty]; exact d.hnt
  -- 7. the three-dart case
  rcases hp : d.p2 with _ | ⟨t2, p3⟩
  · have hLz : d.L = d.z := by simp [d.hL, hp]
    refine G.not_planar_three (fun w => ?_) d.hxy d.hxz d.hyz hfx hfy hnx (hny.trans hLz) hpl
    simpa [hp] using d.hall w
  have hnd := d.hnd
  have hL := d.hL
  have hczp : List.IsChain G.clink (d.z :: d.p2) := d.hchyzp.tail
  rw [hp] at hnd hL hczp
  obtain ⟨hczt, hctp⟩ := List.isChain_cons_cons.mp hczp
  have hndxy : (d.x :: d.y :: t2 :: p3).Nodup :=
    hnd.sublist (((List.sublist_cons_self d.z _).cons_cons d.y).cons_cons d.x)
  have hz : d.z ∉ t2 :: p3 := hnd.tail.tail.notMem
  have havz : ∀ a ∈ d.x :: d.y :: t2 :: p3, a ≠ d.z := by
    intro a ha e
    subst a
    exact hz (List.mem_of_ne_of_mem d.hyz.symm (List.mem_of_ne_of_mem d.hxz.symm ha))
  have hnyz : G.node d.y ≠ d.z := by
    rw [hny, hL, List.getLast_cons_cons, List.getLast_cons_cons, List.getLast_cons_cons]
    exact lift_ne G hz (List.getLast_mem _)
  have hch : List.IsChain (fun a b => (G.clink a b ∧ b ≠ t2) ∨ (a = d.y ∧ b = t2))
      (d.x :: d.y :: t2 :: p3) := by
    rw [List.isChain_cons_cons, List.isChain_cons_cons]
    have hyt2 : d.y ≠ t2 := fun e => hndxy.tail.notMem (e ▸ List.mem_cons_self)
    refine ⟨Or.inl ⟨Or.inr hfx, hyt2⟩, Or.inr ⟨rfl, rfl⟩, ?_⟩
    exact (isChain_mem_tail t2 p3 hctp).imp fun _ _ h =>
      Or.inl ⟨h.1, lift_ne G hndxy.tail.tail.notMem h.2⟩
  -- The edge and face transforms have the same node permutation.
  have hlast : ((G.WalkupE d.z).node ⟨d.y, d.hyz⟩ : G.Dart) =
      (d.x :: d.y :: t2 :: p3).getLast (List.cons_ne_nil _ _) := by
    rw [WalkupE_node_val, ite_ne G hnyz, hny, hL]
    rfl
  have hm : ∀ u : (G.WalkupE d.z).Dart, (u : G.Dart) = d.x →
      Mem2 (d.y :: t2 :: p3) d.y ((G.WalkupE d.z).node u : G.Dart) := by
    intro u hu
    rw [WalkupE_node_val, hu, hnx, ite_ne G d.hyz]
    exact mem2_head_of_mem List.mem_cons_self
  -- 8. `node t2 = z`
  have hnt2 : d.z = G.node t2 := by
    rcases hczt with h | hfz
    · exact h
    exfalso
    obtain ⟨q, hq⟩ := G.exists_moebiusPath_of_lift (W := G.WalkupE d.z) Subtype.val
      (@Subtype.ext _ _) d.z (fun a h => ⟨⟨a, h⟩, rfl⟩) havz hndxy hch
      (by
        rintro a b (⟨hc, -⟩ | ⟨ha, hb⟩)
        · exact WalkupE_clink hc
        · right
          apply Subtype.ext
          rw [WalkupE_face_val, ha, hfy, hfz, hb]
          simp)
      ⟨d.y, d.hyz⟩ hlast hm
    exact d.hE d.z q hq
  -- 9. the final contradiction
  have hfez : G.face (G.edge d.z) = t2 := by rw [hnt2, G.face_edge_node]
  obtain ⟨q, hq⟩ := G.exists_moebiusPath_of_lift (W := G.WalkupF d.z) Subtype.val
    (@Subtype.ext _ _) d.z (fun a h => ⟨⟨a, h⟩, rfl⟩) havz hndxy hch
    (by
      rintro a b (⟨hc, hb⟩ | ⟨ha, hb⟩)
      · exact WalkupF_clink hc (by rw [hfez]; exact hb)
      · exact WalkupF_clink_of_face_node (by rw [ha, hfy]) (by rw [hb, ← hnt2]))
    ⟨d.y, d.hyz⟩ hlast hm
  exact d.hF d.z q hq

end JordanData

/-- One step of Gonthier's induction: a planar hypermap all of whose smaller planar hypermaps
have the Jordan property has it too. -/
private lemma jordan_step (IH : ∀ H : Hypermap, Fintype.card H.Dart < Fintype.card G.Dart →
    H.Planar → H.Jordan) (hpl : G.Planar) : G.Jordan := by
  have hE : ∀ w q, ¬ (G.WalkupE w).MoebiusPath q := fun w =>
    IH _ (by rw [G.card_S_Walkup w]; omega) (G.planar_WalkupE w hpl)
  have hN : ∀ w q, ¬ (G.WalkupN w).MoebiusPath q := fun w =>
    IH _ (by
      have := G.permN.card_S_Walkup w
      change Fintype.card (G.permN.WalkupE w).Dart < Fintype.card G.permN.Dart
      omega) (G.planar_WalkupN w hpl)
  have hF : ∀ w q, ¬ (G.WalkupF w).MoebiusPath q := fun w =>
    IH _ (by
      have := G.permF.card_S_Walkup w
      change Fintype.card (G.permF.WalkupE w).Dart < Fintype.card G.permF.Dart
      omega) (G.planar_WalkupF w hpl)
  rintro (_ | ⟨x, p⟩) hM
  · exact hM
  obtain ⟨hnd, hch, hm⟩ := hM
  set L := (x :: p).getLast (List.cons_ne_nil x p) with hL
  set t := G.nodePerm.symm L with ht_def
  have hnt : G.node t = L := by rw [ht_def, nodePerm_symm_apply, node_face_edge]
  have hLmem : L ∈ x :: p := List.getLast_mem _
  have hxp : x ∉ p := (List.nodup_cons.mp hnd).1
  have htp : t ∈ p := hm.mem_left
  have hnxp : G.node x ∈ p := hm.mem_right
  -- 1. every dart lies on the path
  have hall : ∀ w, w ∈ x :: p := by
    intro w
    by_contra hw
    obtain ⟨q, hq⟩ := G.exists_moebiusPath_of_lift (W := G.WalkupE w) Subtype.val
      Subtype.val_injective w (fun a h => ⟨⟨a, h⟩, rfl⟩) (fun a ha => lift_ne G hw ha) hnd hch
      (fun a b h => WalkupE_clink h) ⟨t, lift_ne G hw (List.mem_cons_of_mem _ htp)⟩
      (by rw [WalkupE_node_val, hnt, ite_ne G (lift_ne G hw hLmem)])
      (fun u hu => by
        rw [WalkupE_node_val, hu, ite_ne G (lift_ne G hw (List.mem_cons_of_mem _ hnxp))]
        exact hm)
    exact hE w q hq
  have hcard : Fintype.card G.Dart = (x :: p).length := by
    rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_univ]
    congr 1
    ext w
    simpa using hall w
  -- 2. the path has at least three darts
  obtain ⟨y, p1, rfl⟩ : ∃ y p1, p = y :: p1 := by
    cases p with
    | nil => simp at htp
    | cons y p1 => exact ⟨y, p1, rfl⟩
  have hxy : x ≠ y := fun e => hxp (e ▸ List.mem_cons_self)
  have hxt : x ≠ t := fun e => hxp (e ▸ htp)
  have hLp : L ∈ y :: p1 := by
    rw [hL, List.getLast_cons_cons]
    exact List.getLast_mem _
  have hLx : L ≠ x := fun e => hxp (e ▸ hLp)
  obtain ⟨z, p2, rfl⟩ : ∃ z p2, p1 = z :: p2 := by
    cases p1 with
    | nil =>
      exfalso
      rcases mem2_cons_iff.mp hm with ⟨hty, hnx⟩ | h
      · have hny : G.node x = y := by simpa using hnx
        have : L = y := by simp [hL]
        rw [← hnt, hty] at this
        exact hxy (G.node_injective (hny.trans this.symm))
      · exact absurd h.mem_left (by simp)
    | cons z p2 => exact ⟨z, p2, rfl⟩
  have hxz : x ≠ z := fun e => hxp (by simp [e])
  have hyz : y ≠ z := fun e => hnd.tail.notMem (e ▸ List.mem_cons_self)
  have hLy : L ≠ y := by
    rw [hL, List.getLast_cons_cons, List.getLast_cons_cons]
    exact lift_ne G hnd.tail.notMem (List.getLast_mem _)
  let d : JordanData G := ⟨x, y, z, p2, t, L, hL, hnd, hnt, hm, hE, hN, hF, hall, hxy, hxt,
    hxz, hyz, hLx, hLy, hch.rel, hch.tail⟩
  have hfx := d.face_x
  have hfy := d.face_y hfx
  have hty := d.t_eq hfx hfy
  exact d.false hpl hfx hfy hty (d.node_x hfx hfy hty)

/-- Gonthier's `planar_Jordan`: a planar hypermap has no Moebius path. -/
theorem planar_Jordan (hpl : G.Planar) : G.Jordan := by
  suffices h : ∀ (n : ℕ) (H : Hypermap), Fintype.card H.Dart < n → H.Planar → H.Jordan from
    h _ G (Nat.lt_succ_self _) hpl
  intro n
  induction n with
  | zero => intro H h; omega
  | succ n ih =>
    intro H hH hHp
    exact H.jordan_step (fun K hK hKp => ih K (by omega) hKp) hHp


/-! ### Trees of edges -/

/-- In a planar hypermap every edge cycle contains a dart `y` that is degenerate
(`clink y y`) or whose edge cycle does not contain `node y` (Gonthier's `Euler_tree`, stated
here for planar rather than Jordan hypermaps; this is the form `kempe.v` uses). If neither held
on the edge cycle of `x`, that cycle would be a whole component with one edge, at most half as
many nodes and faces as darts, against the Euler formula. -/
theorem euler_tree (hpl : G.Planar) (x : G.Dart) :
    ∃ y, G.cedge x y ∧ (G.clink y y ∨ ¬ G.crossEdge y) := by
  classical
  by_contra hcon
  simp only [not_exists, not_and, not_or, not_not] at hcon
  let P : G.Dart → Prop := fun y => G.cedge x y
  have hPe : ∀ y, P (G.edge y) ↔ P y := fun y => by
    change G.edgePerm.SameCycle x (G.edgePerm y) ↔ _
    rw [Equiv.Perm.sameCycle_apply_right]
    rfl
  have hfwd : ∀ y, P y → P (G.node y) := fun y hy =>
    Equiv.Perm.SameCycle.trans hy (hcon y hy).2
  have hiter : ∀ (j : ℕ) (w : G.Dart), P w → P ((G.nodePerm ^ j) w) := by
    intro j
    induction j with
    | zero => exact fun w hw => hw
    | succ j ih =>
      intro w hw
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hfwd _ (ih w hw)
  have hPn : ∀ y, P (G.node y) ↔ P y := by
    intro y
    refine ⟨fun h => ?_, hfwd y⟩
    have hk : 0 < orderOf G.nodePerm := orderOf_pos _
    have hy : (G.nodePerm ^ (orderOf G.nodePerm - 1)) (G.node y) = y := by
      rw [← nodePerm_apply, ← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hk,
        pow_orderOf_eq_one]
      rfl
    rw [← hy]
    exact hiter _ _ h
  have hPf : ∀ y, P (G.face y) ↔ P y := fun y => by
    rw [← hPn, ← hPe, G.edge_node_face]
  let H := G.restrict P hPe hPn hPf
  have hHpl : H.Planar := G.planar_restrict P hPe hPn hPf hpl
  have x0 : P x := Equiv.Perm.SameCycle.refl _ _
  -- one edge cycle
  have hE : numOrbits H.edgePerm = 1 := by
    have hPe' : ∀ y, P (G.edgePerm y) ↔ P y := hPe
    have hsub : H.edgePerm = G.edgePerm.subtypePerm (p := P) hPe' := by
      ext u
      rfl
    rw [numOrbits, Nat.card_eq_one_iff_exists]
    refine ⟨⟦⟨x, x0⟩⟧, fun q => Quotient.inductionOn q fun u => Quotient.sound ?_⟩
    change H.edgePerm.SameCycle u ⟨x, x0⟩
    rw [hsub, Equiv.Perm.sameCycle_subtypePerm]
    exact u.2.symm
  -- nodes and faces have at least two darts
  have hN := two_mul_numOrbits_le H.nodePerm fun u e =>
    (hcon u u.2).1 (Or.inl (congrArg Subtype.val e).symm)
  have hF := two_mul_numOrbits_le H.facePerm fun u e =>
    (hcon u u.2).1 (Or.inr (congrArg Subtype.val e))
  have hC : 0 < H.numComponents := by
    have : Nonempty (Quotient (Relation.EqvGen.setoid H.glink)) := ⟨⟦⟨x, x0⟩⟧⟩
    exact Nat.card_pos
  have heq := (planar_iff_eulerLhs_eq H).mp hHpl
  rw [eulerLhs, eulerRhs, hE] at heq
  rw [Nat.card_eq_fintype_card] at hN hF
  omega

end Hypermap

end MetaMathlibExt.FourColor
