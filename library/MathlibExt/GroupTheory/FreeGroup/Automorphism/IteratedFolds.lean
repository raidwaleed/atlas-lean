/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.Automorphism.Folds

/-!
# Folding a turn that degenerates

Suppose that a turn at a level of the largest factor degenerates after `k + 1` steps. Either it
degenerates after `k` steps already, or a simultaneous fold lowers the number of edges at the
largest factor or lifts the turn to one that degenerates after `k` steps. In the last case we
keep track of the number of edges at the largest factor outside the affected level. The two
estimates allow induction on the number of steps in the proof of the triangular cover theorem.
-/

open FreeGroup renaming IsEdgePath → Walk

namespace MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal

section Improve

variable {G : Type} [Group G] {φ : MulAut G} {K : ℕ}

noncomputable section

namespace Fork

variable {R : Rep φ K} {r : R.X → ℕ} {h : ℕ} (Q : Fork R r h)

private def raw (U : R.X → List (Q.Y × Bool)) : Q.Y → List (Q.Y × Bool)
  | .inl x => U x
  | .inr i => Q.trim i.1

private def next (U : R.X → List (Q.Y × Bool)) (x : Q.Y) := FreeGroup.reduce (Q.raw U x)

private def grade : Q.Y → ℕ
  | .inl x => r x
  | .inr _ => h

private def tip (d : R.X × Bool) : Q.Z :=
  if Q.good d then .inr (Q.key d) else .inl (dsrc R d)

private def start : Q.Y → Q.Z
  | .inl x => Q.tip (x, true)
  | .inr i => .inl (dsrc R i.1)

private def finish : Q.Y → Q.Z
  | .inl x => Q.tip (x, false)
  | .inr i => .inr i

private def vertex : Q.Z → Q.Z
  | .inl v => .inl (R.F v)
  | .inr i => if Q.selected i.1 then Q.tip (dflip Q.c) else Q.tip (Q.D i.1)

private def mark := (wordHom Q.θ).comp R.j

private structure Valid (Q : Fork R r h) (U : R.X → List (Q.Y × Bool)) : Prop where
  walk : ∀ x, Walk Q.start Q.finish (Q.vertex (Q.start x)) (Q.next U x) (Q.vertex (Q.finish x))
  inj : Function.Injective Q.mark
  based : ∀ g, Walk Q.start Q.finish (.inl R.o) (Q.mark g).toWord (.inl R.o)
  equi : ∀ v, wordHom (Q.next U) (wordHom Q.θ v) = wordHom Q.θ (wordHom R.f v)
  conn : ∀ v, ∃ l, Walk Q.start Q.finish (.inl R.o) l v
  surj : ∀ l, Walk Q.start Q.finish (.inl R.o) l (.inl R.o) → ∃ g, Q.mark g = FreeGroup.mk l

private def rep {U : R.X → List (Q.Y × Bool)} (hv : Q.Valid U) : Rep φ K where
  V := Q.Z
  X := Q.Y
  finV := inferInstance
  decV := inferInstance
  finX := inferInstance
  decX := inferInstance
  ι := Q.start
  τ := Q.finish
  f := Q.next U
  F := Q.vertex
  walk := hv.walk
  j := Q.mark
  inj := hv.inj
  o := .inl R.o
  based := hv.based
  c := wordHom Q.θ R.c
  equi := by
    intro g
    change wordHom (Q.next U) (wordHom Q.θ (R.j g)) = _
    rw [hv.equi, R.map_mark, map_mul, map_mul, map_inv]
    rfl
  conn := hv.conn
  surj := hv.surj
  size := by
    simp only [Y, Z, Fintype.card_sum]
    have := R.size
    omega

/- A seed records the original turn and the number of steps until it reaches the fork. -/
private def Seed (n : ℕ) : Prop :=
  ∃ x, r x = h ∧ ∃ (p : List (R.X × Bool)) (a : R.X × Bool) (l : List (R.X × Bool))
    (b : R.X × Bool) (q : List (R.X × Bool)), R.f x = p ++ a :: (l ++ b :: q) ∧
    (∀ i ∈ l, r i.1 < h) ∧ TurnOK R r h (dflip a, FreeGroup.mk l, b) ∧
    (graphTurn R.toGraphRepresentative Q.P Q.D)^[n] (dflip a, FreeGroup.mk l, b) = (Q.A, Q.gap, Q.B)

/- In the equality case all new edges lie on one top level and reduction preserves the
weight of every image at the affected grade. These are the hypotheses for lifting the seed. -/
private structure Saturated (Q : Fork R r h) (U : R.X → List (Q.Y × Bool)) (t : ℝ)
    (s : Q.Y → ℕ) (p : ℕ → ℝ) (u w : Q.Y → ℝ) (j : ℕ) : Prop where
  canon : Levels (incidence (Q.next U)) s p u w
  le : ∀ z, p (s z) ≤ t
  eq : p j = t
  below : ∀ z, Q.grade z < h → levelWeight s w j z = 0
  new : ∀ i, s (.inr i) = j
  exactWt : ∀ z, Q.grade z = h →
    wt (levelWeight s w j) (Q.next U z) = wt (levelWeight s w j) (Q.raw U z) ∧
      wt (levelWeight s w j) (Q.raw U z) = t * levelWeight s w j z

private theorem extract {t : ℝ} {p u w} {n : ℕ} (hf : Failure R t r p u w h (n + 1)) :
    Failure R t r p u w h n ∨ ∃ Q : Fork R r h, Q.Seed n := by
  obtain ⟨hc, hle, hh, hr, P, D, hd, x, hx, pre, a, l, b, post, he, ha, hl, hb, c, hdeg⟩ := hf
  have hw := levelWeight_nonneg (r := r) hc.wpos h
  have hpos : ∀ z, 0 < levelWeight r w h z ↔ r z = h := fun _ => levelWeight_pos hc.wpos
  have hdown : ∀ i, ∀ j ∈ R.f i, r j.1 ≤ r i := fun i j hm =>
    hc.le i j.1 (List.count_pos_iff.mpr (List.mem_map_of_mem hm)).ne'
  have hl' : ∀ i ∈ l, r i.1 < h := by
    intro i hi
    have h1 := hdown x i (by rw [he]; simp [hi])
    have h2 : r i.1 ≠ h := fun h' => (hpos _ |>.mpr h').ne' ((wt_eq_zero hw).mp hl _ hi)
    omega
  have hp : ∀ d : R.X × Bool, r d.1 = h → ∃ q,
      dirWord R.f d = P d ++ D d :: q ∧ (∀ i ∈ P d, r i.1 < h) ∧ r (D d).1 = h := by
    intro d hdh
    obtain ⟨q, hq, hp, hd⟩ := hd d hdh
    exact ⟨q, hq, lower_prefix (R := R) hc hdh hq hp, hd⟩
  have ht : TurnOK R r h (dflip a, FreeGroup.mk l, b) :=
    turnOK_init R hw hpos hdown hx he ha hl hb
  have hn := turnOK_iter R hdown hp ht n
  rw [Function.iterate_succ_apply'] at hdeg
  generalize hz : (graphTurn R.toGraphRepresentative P D)^[n] (dflip a, FreeGroup.mk l, b) = z at hn
  rcases z with ⟨A, g, B⟩
  change graphTurn R.toGraphRepresentative P D
    ((graphTurn R.toGraphRepresentative P D)^[n] (dflip a, FreeGroup.mk l, b)) = _ at hdeg
  rw [hz] at hdeg
  simp only [graphTurn, Prod.mk.injEq] at hdeg
  obtain ⟨hA, hg, hB⟩ := hdeg
  rw [mul_assoc, inv_mul_eq_one] at hg
  by_cases hne : B = A
  · subst B
    have h0 : wordHom R.f g = 1 := mul_right_cancel (hg.symm.trans (one_mul _).symm)
    have hv : g = 1 := by
      have h' : Walk R.ι R.τ (dsrc R A) g.toWord (dsrc R A) := hn.2.2.2
      simpa only [FreeGroup.mk_toWord] using loop_dies R h' (by rwa [FreeGroup.mk_toWord])
    subst g
    exact .inl ⟨hc, hle, hh, hr, P, D, hd, x, hx, pre, a, l, b, post, he, ha, hl, hb, A, hz⟩
  let E : Fork R r h := ⟨A, B, g, P, D, c, hn, hne, hdown, hp, hA, hB, hg.symm⟩
  exact .inr ⟨E, x, hx, pre, a, l, b, post, he, hl', ht, hz⟩

private theorem selA : Q.selected Q.A := .inl rfl

private theorem selB : Q.selected Q.B := .inr rfl

private theorem c_level : r Q.c.1 = h := by
  obtain ⟨_, _, _, hh⟩ := Q.pd Q.A Q.ok.1
  rwa [Q.da] at hh

private theorem keys (i : Q.I) : Q.key i.val = i := by
  rw [key, dite_eq_left i.property]

private theorem key_eq {d : R.X × Bool} (hd : Q.good d) (hn : d ≠ Q.B) : (Q.key d).1 = d := by
  rw [key, dite_eq_left ⟨hd, hn⟩]

private theorem keyAB : Q.key Q.B = Q.key Q.A := by
  apply Subtype.ext
  rw [Q.key_eq Q.goodA Q.ne.symm, key, dite_eq_right (fun h => h.2 rfl)]

private theorem key_selected {d : R.X × Bool} (hd : Q.selected d) : Q.key d = Q.key Q.A := by
  rcases hd with rfl | rfl
  · rfl
  · exact Q.keyAB

private theorem selected_image {d : R.X × Bool} (hd : Q.selected d) : Q.D d = Q.c := by
  rcases hd with rfl | rfl
  · exact Q.da
  · exact Q.db

private theorem key_sel {d : R.X × Bool} (hd : Q.good d) :
    Q.selected (Q.key d).val ↔ Q.selected d := by
  by_cases hb : d = Q.B
  · subst d
    rw [Q.keyAB, Q.key_eq Q.goodA Q.ne.symm]
    exact iff_of_true Q.selA Q.selB
  · rw [Q.key_eq hd hb]

private theorem good_next {d : R.X × Bool} (hd : Q.good d) (hn : ¬ Q.selected d) :
    Q.good (Q.D d) := by
  obtain ⟨_, _, _, hh⟩ := Q.pd d hd.1
  obtain ⟨_ | n, hsel⟩ := hd.2
  · exact (hn hsel).elim
  exact ⟨hh, n, by rwa [Function.iterate_succ_apply] at hsel⟩

private theorem shift_lower (d : R.X × Bool) : ∀ i ∈ Q.shift d, r i.1 < h := by
  rw [shift]
  split
  · exact Q.ok.2.2.1
  · simp

private theorem shift_walk (d : R.X × Bool) (hd : Q.good d) :
    Walk R.ι R.τ (dsrc R (Q.key d).val) (Q.shift d) (dsrc R d) := by
  by_cases hb : d = Q.B
  · subst d
    rw [Q.keyAB, Q.key_eq Q.goodA Q.ne.symm, shift, ite_eq_left rfl]
    exact Q.ok.2.2.2
  · rw [Q.key_eq hd hb, shift, ite_eq_right hb]
    rfl

private theorem shift_image {d : R.X × Bool} (hd : Q.good d) :
    wordHom R.f (FreeGroup.mk (Q.shift d)) * FreeGroup.mk (Q.P d) =
      FreeGroup.mk (Q.P (Q.key d).val) := by
  by_cases hb : d = Q.B
  · subst d
    rw [Q.keyAB, Q.key_eq Q.goodA Q.ne.symm, shift, ite_eq_left rfl, FreeGroup.mk_toWord]
    exact Q.slide
  · rw [Q.key_eq hd hb, shift, ite_eq_right hb, ← FreeGroup.one_eq_mk, map_one, one_mul]

private theorem code_mk (l : List (R.X × Bool)) :
    FreeGroup.mk (Q.code l) = wordHom Q.θ (FreeGroup.mk l) := wordHom_mk _ _

private theorem code_app (l q : List (R.X × Bool)) :
    Q.code (l ++ q) = Q.code l ++ Q.code q := List.flatMap_append ..

private theorem code_dir (a : R.X × Bool) :
    Q.code [a] = Q.head a ++ [Q.old a] ++ FreeGroup.invRev (Q.head (dflip a)) :=
  code_single Sum.inl Q.head a

private theorem head_off {a : R.X × Bool} (ha : r a.1 ≠ h) : Q.head a = [] :=
  ite_eq_right fun e => ha e.1

private theorem trim_off {a : R.X × Bool} (ha : r a.1 ≠ h) : Q.trim a = [] :=
  ite_eq_right fun e => ha e.1

private theorem code_low {l : List (R.X × Bool)} (hl : ∀ a ∈ l, r a.1 < h) : Q.code l = Q.up l := by
  refine code_unchanged Sum.inl Q.θ fun a ha => ?_
  rw [θ, Q.head_off (a := (a.1, true)) (hl a ha).ne, Q.head_off (a := (a.1, false)) (hl a ha).ne]
  rfl

private def Allowed : Q.Y × Bool → Prop
  | (.inl x, b) => r x < h ∨ (x, b) = Q.c
  | (.inr _, b) => b = true

private theorem head_allowed (d : R.X × Bool) : ∀ a ∈ Q.head d, Q.Allowed a := by
  intro a ha
  rw [head] at ha
  split at ha
  · simp only [List.mem_append, List.mem_singleton, FreeGroup.invRev, up,
      List.mem_reverse, List.mem_map] at ha
    rcases ha with ⟨_, ⟨b, hb, rfl⟩, rfl⟩ | rfl
    · exact Or.inl (Q.shift_lower d b hb)
    · exact rfl
  · simp at ha

private theorem trim_allowed (d : R.X × Bool) : ∀ a ∈ Q.trim d, Q.Allowed a := by
  intro a ha
  rw [trim] at ha
  split at ha
  next hd =>
    obtain ⟨_, _, hp, _⟩ := Q.pd _ hd.1
    rw [Q.code_low hp] at ha
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact Or.inl (hp b hb)
    · exact Q.head_allowed _ _ ha
    · split at ha
      · obtain rfl := List.mem_singleton.mp ha
        exact Or.inr rfl
      · simp at ha
  next => simp at ha

private theorem trim_end (d : R.X × Bool) : Q.trim d = [] ∨
    ∃ p b, Q.trim d = p ++ [b] ∧ ¬ Q.Allowed (dflip b) := by
  rw [trim]
  split
  next hd =>
    right
    split
    next hsel =>
      refine ⟨_, Q.old Q.c, rfl, ?_⟩
      change ¬ (r Q.c.1 < h ∨ (Q.c.1, !Q.c.2) = Q.c)
      rw [Q.c_level]
      generalize Q.c = c
      rcases c with ⟨x, _ | _⟩ <;> simp
    next hn =>
      rw [List.append_nil, head, ite_eq_left (Q.good_next hd hn), ← List.append_assoc]
      exact ⟨_, Q.tok (Q.D d), rfl, by simp [tok, dflip, Allowed]⟩
  next => exact .inl rfl

private theorem trim_prefix (d : R.X × Bool) : Q.trim d <+: Q.code (dirWord R.f d) := by
  rw [trim]
  split
  next hd =>
    obtain ⟨l, he, _, _⟩ := Q.pd _ hd.1
    rw [he, show Q.D d :: l = [Q.D d] ++ l from rfl, code_app, code_app, code_dir]
    split
    next hsel =>
      rw [Q.selected_image hsel]
      exact ⟨FreeGroup.invRev (Q.head (dflip Q.c)) ++ Q.code l, by simp [List.append_assoc]⟩
    next =>
      exact ⟨[Q.old (Q.D d)] ++ FreeGroup.invRev (Q.head (dflip (Q.D d))) ++ Q.code l,
        by simp [List.append_assoc]⟩
  next => exact ⟨_, rfl⟩

private theorem trim_suffix (i : R.X) :
    Q.trim (i, false) <+: FreeGroup.invRev (Q.code (R.f i)) := by
  unfold code
  rw [← flatMap_invRev]
  exact Q.trim_prefix (i, false)

private theorem trim_before {d : R.X × Bool} {p q : List (Q.Y × Bool)} {a : Q.Y × Bool}
    (hp : Q.trim d <+: p ++ a :: q) (hn : ¬ Q.Allowed a) : Q.trim d <+: p := by
  obtain ⟨u, hu⟩ := hp
  rcases List.append_eq_append_iff.mp hu with ⟨l, hl, _⟩ | ⟨l, hl, he⟩
  · exact ⟨l, hl.symm⟩
  · cases l with
    | nil => exact ⟨[], by rw [hl]; simp⟩
    | cons b l =>
      have hb : a = b := (List.cons.inj he).1
      exact (hn (Q.trim_allowed _ a (by rw [hl, hb]; simp))).elim

private theorem cut : ∃ U, Q.Split U := by
  suffices ∀ x, ∃ l, Q.code (R.f x) = Q.trim (x, true) ++ l ++
      FreeGroup.invRev (Q.trim (x, false)) by
    choose U hU using this
    exact ⟨U, hU⟩
  intro x
  have hp : Q.trim (x, true) <+: Q.code (R.f x) := Q.trim_prefix (x, true)
  rcases Q.trim_end (x, false) with he | ⟨p, b, he, hn⟩
  · obtain ⟨l, hl⟩ := hp
    exact ⟨l, by rw [he, FreeGroup.invRev_empty, List.append_nil, hl]⟩
  obtain ⟨q, hq⟩ := Q.trim_suffix x
  have hw : Q.code (R.f x) = FreeGroup.invRev q ++ dflip b :: FreeGroup.invRev p := by
    rw [← FreeGroup.invRev_invRev (L₁ := Q.code (R.f x)), ← hq, he,
      FreeGroup.invRev_append, FreeGroup.invRev_append]
    rfl
  rw [hw] at hp
  obtain ⟨l, hl⟩ := Q.trim_before hp hn
  exact ⟨l, by rw [hw, hl, he, FreeGroup.invRev_append]; rfl⟩

private theorem shift_off {a : R.X × Bool} (ha : ¬ Q.good a) : Q.shift a = [] := by
  rw [shift, ite_eq_right (show a ≠ Q.B by intro he; exact ha (he ▸ Q.goodB))]

private theorem tip_off {a : R.X × Bool} (ha : r a.1 ≠ h) : Q.tip a = .inl (dsrc R a) :=
  ite_eq_right fun e => ha e.1

private theorem up_walk {v z : R.V} {l : List (R.X × Bool)}
    (hl : ∀ a ∈ l, r a.1 < h) (hw : Walk R.ι R.τ v l z) :
    Walk Q.start Q.finish (.inl v) (Q.up l) (.inl z) := by
  induction l generalizing v with
  | nil => exact congrArg Sum.inl hw
  | cons a l ih =>
    have hn := (hl a List.mem_cons_self).ne
    have hl' := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    rcases a with ⟨x, _ | _⟩ <;>
      obtain ⟨rfl, h'⟩ := hw <;>
      simp only [up, List.map_cons, old, Walk, start, finish, Q.tip_off (a := (x, true)) hn,
        Q.tip_off (a := (x, false)) hn, dsrc, lstart, ite_true, Bool.false_eq_true, ite_false,
        true_and] <;>
      exact ih hl' h'

private theorem head_walk (d : R.X × Bool) :
    Walk Q.start Q.finish (.inl (dsrc R d)) (Q.head d) (Q.tip d) := by
  by_cases hd : Q.good d
  · rw [head, tip, ite_eq_left hd, ite_eq_left hd]
    apply walk_append (walk_rev (Q.up_walk (Q.shift_lower d) (Q.shift_walk d hd)))
    exact ⟨rfl, rfl⟩
  · simp [head, tip, hd, Walk]

private theorem old_walk (d : R.X × Bool) :
    Walk Q.start Q.finish (Q.tip d) [Q.old d] (Q.tip (dflip d)) := by
  rcases d with ⟨_, _ | _⟩ <;> exact ⟨rfl, rfl⟩

private theorem θ_walk (x : R.X) :
    Walk Q.start Q.finish (.inl (R.ι x)) (Q.θ x) (.inl (R.τ x)) :=
  walk_append (walk_append (Q.head_walk (x, true)) (Q.old_walk (x, true)))
    (walk_rev (Q.head_walk (x, false)))

private theorem code_walk {a b : R.V} {l : List (R.X × Bool)} (hl : Walk R.ι R.τ a l b) :
    Walk Q.start Q.finish (.inl a) (Q.code l) (.inl b) :=
  walk_map (π := Sum.inl) Q.θ_walk hl

private theorem trim_walk (d : R.X × Bool) :
    Walk Q.start Q.finish (.inl (R.F (dsrc R d))) (Q.trim d) (Q.vertex (Q.tip d)) := by
  by_cases hd : Q.good d
  · rw [trim, tip, ite_eq_left hd, ite_eq_left hd, vertex]
    obtain ⟨l, he, _, _⟩ := Q.pd d hd.1
    have hw := walk_dirWord R d
    rw [he] at hw
    obtain ⟨v, hv, hv'⟩ := walk_split hw
    rw [walk_head R hv'] at hv
    apply walk_append (walk_append (Q.code_walk hv) (Q.head_walk _))
    by_cases hs : Q.selected d
    · rw [ite_eq_left hs, ite_eq_left ((Q.key_sel hd).mpr hs), Q.selected_image hs]
      exact Q.old_walk _
    · rw [ite_eq_right hs, ite_eq_right (mt (Q.key_sel hd).mp hs),
        Q.key_eq hd (fun h => hs (.inr h))]
      rfl
  · simp [trim, tip, hd, vertex, Walk]

private theorem raw_walk {U : R.X → List (Q.Y × Bool)} (hs : Q.Split U) (i : Q.Y) :
    Walk Q.start Q.finish (Q.vertex (Q.start i)) (Q.raw U i) (Q.vertex (Q.finish i)) := by
  cases i with
  | inr i =>
    have hw := Q.trim_walk i.val
    rw [tip, ite_eq_left i.property.1, Q.keys i] at hw
    exact hw
  | inl i =>
    have hw := Q.code_walk (R.walk i)
    rw [hs i] at hw
    obtain ⟨v, hv, hv'⟩ := walk_split hw
    obtain ⟨u, hu, hu'⟩ := walk_split hv
    have he : u = Q.vertex (Q.tip (i, true)) := walk_unique hu (Q.trim_walk (i, true))
    have he' : v = Q.vertex (Q.tip (i, false)) := by
      have hh := walk_rev hv'
      rw [FreeGroup.invRev_invRev] at hh
      exact walk_unique hh (Q.trim_walk (i, false))
    rw [he, he'] at hu'
    exact hu'

private def baseVertex : Q.Z → R.V
  | .inl v => v
  | .inr i => dsrc R i.val

private def back : Q.Y → List (R.X × Bool)
  | .inl x => Q.shift (x, true) ++ [(x, true)] ++ FreeGroup.invRev (Q.shift (x, false))
  | .inr _ => []

private def gauge : Q.Z → FreeGroup Q.Y
  | .inl _ => 1
  | .inr i => (FreeGroup.of (.inr i))⁻¹

private theorem leg (a : R.X × Bool) :
    Walk R.ι R.τ (Q.baseVertex (Q.tip a)) (Q.shift a) (dsrc R a) := by
  by_cases ha : Q.good a
  · rw [tip, ite_eq_left ha]
    exact Q.shift_walk a ha
  · rw [tip, ite_eq_right ha, Q.shift_off ha]
    rfl

private theorem back_walk (i : Q.Y) :
    Walk R.ι R.τ (Q.baseVertex (Q.start i)) (Q.back i) (Q.baseVertex (Q.finish i)) := by
  cases i with
  | inr i => rfl
  | inl x =>
    exact walk_append (walk_append (Q.leg (x, true)) (walk_single R (x, true)))
      (walk_rev (Q.leg (x, false)))

private theorem back_up {l : List (R.X × Bool)} (hl : ∀ a ∈ l, r a.1 < h) :
    wordHom Q.back (FreeGroup.mk (Q.up l)) = FreeGroup.mk l := by
  induction l with
  | nil => simp [up, ← FreeGroup.one_eq_mk]
  | cons a l ih =>
    have hx := (hl a List.mem_cons_self).ne
    have he : wordHom Q.back (FreeGroup.of (.inl a.1)) = FreeGroup.of a.1 := by
      have h1 : ¬ Q.good (a.1, true) := fun e => hx e.1
      have h2 : ¬ Q.good (a.1, false) := fun e => hx e.1
      rw [wordHom_of, back, Q.shift_off h1, Q.shift_off h2]
      rfl
    have h' : wordHom Q.back (FreeGroup.mk [Q.old a]) = FreeGroup.mk [a] := by
      rcases a with ⟨x, _ | _⟩
      · rw [old, FreeGroup.mk_eq_inv_of, FreeGroup.mk_eq_inv_of, map_inv]
        exact congrArg Inv.inv he
      · exact he
    rw [show Q.up (a :: l) = [Q.old a] ++ Q.up l from rfl, ← FreeGroup.mul_mk,
      map_mul, h', ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)), FreeGroup.mul_mk]
    rfl

private theorem back_head (d : R.X × Bool) :
    wordHom Q.back (FreeGroup.mk (Q.head d)) = (FreeGroup.mk (Q.shift d))⁻¹ := by
  by_cases hd : Q.good d
  · rw [head, ite_eq_left hd, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, map_mul, map_inv,
      Q.back_up (Q.shift_lower d), tok, FreeGroup.mk_eq_of, wordHom_of, back,
      ← FreeGroup.one_eq_mk, mul_one]
  · simp [head, hd, Q.shift_off hd, ← FreeGroup.one_eq_mk]

private theorem back_theta (x : FreeGroup R.X) : wordHom Q.back (wordHom Q.θ x) = x := by
  have he : (wordHom Q.back).comp (wordHom Q.θ) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, wordHom_of, θ, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
      ← FreeGroup.inv_mk, map_mul, map_inv, map_mul, Q.back_head, Q.back_head, old,
      FreeGroup.mk_eq_of, wordHom_of, back, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
      ← FreeGroup.inv_mk, FreeGroup.mk_eq_of, MonoidHom.id_apply]
    group
  exact DFunLike.congr_fun he x

private theorem theta_shift (d : R.X × Bool) :
    wordHom Q.θ (FreeGroup.mk (Q.shift d)) * FreeGroup.mk (Q.head d) =
      (Q.gauge (Q.tip d))⁻¹ := by
  by_cases hd : Q.good d
  · rw [← code_mk, code_low _ (Q.shift_lower d), head, tip, ite_eq_left hd, ite_eq_left hd,
      ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_cancel_left, gauge, inv_inv]
    rfl
  · simp [head, tip, hd, Q.shift_off hd, gauge, ← FreeGroup.one_eq_mk]

private theorem theta_back (i : Q.Y) : wordHom Q.θ (wordHom Q.back (FreeGroup.of i)) =
    (Q.gauge (Q.start i))⁻¹ * FreeGroup.of i * Q.gauge (Q.finish i) := by
  cases i with
  | inr i => simp [wordHom_of, back, start, finish, gauge, ← FreeGroup.one_eq_mk]
  | inl x =>
    have hm := congrArg Inv.inv (Q.theta_shift (x, false))
    rw [mul_inv_rev, inv_inv] at hm
    rw [wordHom_of, back, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk,
      map_mul, map_inv, map_mul, FreeGroup.mk_eq_of, wordHom_of, θ,
      ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, old, FreeGroup.mk_eq_of,
      start, finish, ← Q.theta_shift, ← hm]
    group

private theorem onto {l : List (Q.Y × Bool)}
    (hl : Walk Q.start Q.finish (.inl R.o) l (.inl R.o)) : ∃ g, Q.mark g = FreeGroup.mk l := by
  have h := walk_map (π := Q.baseVertex) Q.back_walk hl
  obtain ⟨g, hg⟩ := R.surj _ h
  rw [wordHom_mk] at hg
  refine ⟨g, ?_⟩
  have hθ : ∀ d, ((wordHom Q.θ).comp (wordHom Q.back)) (FreeGroup.mk [d]) =
      (Q.gauge (lstart Q.start Q.finish d))⁻¹ * MonoidHom.id _ (FreeGroup.mk [d]) *
        Q.gauge (lfinish Q.start Q.finish d) := by
    rintro ⟨i, _ | _⟩
    · rw [FreeGroup.mk_eq_inv_of, MonoidHom.comp_apply, map_inv, map_inv, theta_back,
        MonoidHom.id_apply, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
      rfl
    · exact Q.theta_back i
  have ht := walk_telescope _ _ _ hθ hl
  rw [mark, MonoidHom.comp_apply, hg]
  simpa only [MonoidHom.comp_apply, MonoidHom.id_apply, gauge, inv_one, one_mul, mul_one] using ht

private theorem next_of (U : R.X → List (Q.Y × Bool)) (i : Q.Y) :
    wordHom (Q.next U) (FreeGroup.of i) = FreeGroup.mk (Q.raw U i) := by
  rw [wordHom, FreeGroup.lift_apply_of, next, FreeGroup.reduce.self]

private theorem next_up {U : R.X → List (Q.Y × Bool)} (hs : Q.Split U)
    {l : List (R.X × Bool)} (hl : ∀ a ∈ l, r a.1 < h) :
    wordHom (Q.next U) (FreeGroup.mk (Q.up l)) = wordHom Q.θ (wordHom R.f (FreeGroup.mk l)) := by
  induction l with
  | nil => simp [up, ← FreeGroup.one_eq_mk]
  | cons a l ih =>
    have hx := (hl _ List.mem_cons_self).ne
    have he : wordHom (Q.next U) (FreeGroup.of (.inl a.1)) =
        wordHom Q.θ (wordHom R.f (FreeGroup.of a.1)) := by
      have he := hs a.1
      rw [Q.trim_off (a := (a.1, true)) hx, Q.trim_off (a := (a.1, false)) hx,
        FreeGroup.invRev_empty, List.nil_append, List.append_nil] at he
      rw [next_of, raw, ← he, code_mk, wordHom_of]
    have he' : wordHom (Q.next U) (FreeGroup.mk [Q.old a]) =
        wordHom Q.θ (wordHom R.f (FreeGroup.mk [a])) := by
      rcases a with ⟨x, _ | _⟩
      · rw [old, FreeGroup.mk_eq_inv_of, map_inv, FreeGroup.mk_eq_inv_of, map_inv, map_inv]
        exact congrArg Inv.inv he
      · exact he
    rw [show Q.up (a :: l) = [Q.old a] ++ Q.up l from rfl, ← FreeGroup.mul_mk, map_mul,
      he', ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)), ← map_mul, ← map_mul,
      FreeGroup.mul_mk]
    rfl

private theorem d_key {d : R.X × Bool} (hd : Q.good d) : Q.D (Q.key d).val = Q.D d := by
  by_cases hb : d = Q.B
  · rw [hb, Q.keyAB, Q.key_eq Q.goodA Q.ne.symm, Q.da, Q.db]
  · rw [Q.key_eq hd hb]

private theorem trim_key {d : R.X × Bool} (hd : Q.good d) :
    FreeGroup.mk (Q.trim (Q.key d).val) = wordHom Q.θ (wordHom R.f (FreeGroup.mk (Q.shift d))) *
      FreeGroup.mk (Q.trim d) := by
  have he := Q.shift_image hd
  simp only [trim, ite_eq_left hd, ite_eq_left (Q.key d).property.1, Q.d_key hd,
    Q.key_sel hd, ← FreeGroup.mul_mk, Q.code_mk, ← he, map_mul, mul_assoc]

private theorem next_head {U : R.X → List (Q.Y × Bool)} (hs : Q.Split U) (d : R.X × Bool) :
    wordHom (Q.next U) (FreeGroup.mk (Q.head d)) = FreeGroup.mk (Q.trim d) := by
  by_cases hd : Q.good d
  · rw [head, ite_eq_left hd, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, map_mul, map_inv,
      Q.next_up hs (Q.shift_lower d), tok, FreeGroup.mk_eq_of, next_of, raw, Q.trim_key hd,
      inv_mul_cancel_left]
  · simp [trim, head, hd, ← FreeGroup.one_eq_mk]

private theorem intertwine {U : R.X → List (Q.Y × Bool)} (hs : Q.Split U)
    (v : FreeGroup R.X) :
    wordHom (Q.next U) (wordHom Q.θ v) = wordHom Q.θ (wordHom R.f v) := by
  have he : (wordHom (Q.next U)).comp (wordHom Q.θ) = (wordHom Q.θ).comp (wordHom R.f) := by
    apply FreeGroup.ext_hom
    intro x
    have hf : wordHom R.f (FreeGroup.of x) = FreeGroup.mk (R.f x) := by simp [wordHom]
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hf, ← code_mk, hs x, wordHom_of,
      θ, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, map_mul, map_inv,
      map_mul, Q.next_head hs, Q.next_head hs, old, FreeGroup.mk_eq_of, next_of, raw,
      ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
  exact DFunLike.congr_fun he v

section MarkerHeads

variable {U : R.X → List (Q.Y × Bool)} {t : ℝ} {s : Q.Y → ℕ} {p : ℕ → ℝ} {u w : Q.Y → ℝ}
    {j : ℕ} {P' : Q.Y × Bool → List (Q.Y × Bool)} {D' : Q.Y × Bool → Q.Y × Bool}

private def Chart (U : R.X → List (Q.Y × Bool)) (s : Q.Y → ℕ) (w : Q.Y → ℝ) (j : ℕ)
    (P' : Q.Y × Bool → List (Q.Y × Bool)) (D' : Q.Y × Bool → Q.Y × Bool) : Prop :=
  ∀ d : Q.Y × Bool, s d.1 = j → ∃ l, dirWord (Q.next U) d = P' d ++ D' d :: l ∧
    wt (levelWeight s w j) (P' d) = 0 ∧ s (D' d).1 = j

private theorem pos_iff (hc : Q.Saturated U t s p u w j) (i : Q.Y) :
    0 < levelWeight s w j i ↔ s i = j := levelWeight_pos hc.canon.wpos

private theorem nonnegative (hc : Q.Saturated U t s p u w j) (i : Q.Y) :
    0 ≤ levelWeight s w j i := levelWeight_nonneg hc.canon.wpos j i

private theorem chart_exists (hc : Q.Saturated U t s p u w j) (ht : 0 < t) :
    ∃ P' D', Q.Chart U s w j P' D' := by
  have he : ∀ d : Q.Y × Bool, ∃ (a : List (Q.Y × Bool)) (b : Q.Y × Bool), s d.1 = j →
      ∃ l, dirWord (Q.next U) d = a ++ b :: l ∧ wt (levelWeight s w j) a = 0 ∧ s b.1 = j := by
    intro d
    by_cases hd : s d.1 = j
    · have hpos : 0 < wt (levelWeight s w j) (dirWord (Q.next U) d) := by
        have he : wt (levelWeight s w j) (dirWord (Q.next U) d) =
            wt (levelWeight s w j) (Q.next U d.1) := by
          rcases d with ⟨z, _ | _⟩ <;> simp [dirWord, wt_invRev]
        rw [he, wt_eq_sum]
        have hg := hc.canon.right d.1
        rw [hd, hc.eq, Finset.sum_filter] at hg
        have ht' : 0 < t * w d.1 := mul_pos ht (hc.canon.wpos _)
        rw [← hg] at ht'
        exact ht'.trans_eq (Finset.sum_congr rfl fun z _ => by
          simp only [levelWeight]; split_ifs <;> simp [incidence])
      obtain ⟨a, b, l, ha, hz, hb⟩ := first_letter (Q.nonnegative hc) hpos
      exact ⟨a, b, fun _ => ⟨l, ha, (wt_eq_zero (Q.nonnegative hc)).mpr hz,
        (Q.pos_iff hc _).mp hb⟩⟩
    · exact ⟨[], d, fun h => (hd h).elim⟩
  choose P' D' h' using he
  exact ⟨P', D', h'⟩

private theorem old_zero (hc : Q.Saturated U t s p u w j)
    {l : List (R.X × Bool)} (hl : ∀ a ∈ l, r a.1 < h) :
    wt (levelWeight s w j) (Q.up l) = 0 := by
  apply (wt_eq_zero (Q.nonnegative hc)).mpr
  intro z hz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
  exact hc.below _ (hl a ha)

private def prefixWord (d : R.X × Bool) :=
  Q.code (Q.P (Q.key d).val) ++ FreeGroup.invRev (Q.up (Q.shift (Q.D d)))

private theorem raw_marker (U : R.X → List (Q.Y × Bool)) {d : R.X × Bool} (hd : Q.good d)
    (hn : Q.good (Q.D d)) :
    ∃ l, Q.raw U (Q.tok d).1 = Q.prefixWord d ++ Q.tok (Q.D d) :: l := by
  refine ⟨if Q.selected (Q.key d).val then [Q.old Q.c] else [], ?_⟩
  simp only [tok, raw, trim, ite_eq_left (Q.key d).property.1, Q.d_key hd, head,
    ite_eq_left hn, prefixWord, List.append_assoc, List.singleton_append]

private theorem prefix_zero (hc : Q.Saturated U t s p u w j) (d : R.X × Bool) :
    wt (levelWeight s w j) (Q.prefixWord d) = 0 := by
  obtain ⟨_, _, hp, _⟩ := Q.pd _ (Q.key d).property.1.1
  rw [prefixWord, wt_append, wt_invRev, Q.code_low hp, Q.old_zero hc hp,
    Q.old_zero hc (Q.shift_lower _), zero_add]

private theorem prefix_eq {d : R.X × Bool} (hd : Q.good d) :
    FreeGroup.mk (Q.prefixWord d) = wordHom Q.θ
      (wordHom R.f (FreeGroup.mk (Q.shift d)) * FreeGroup.mk (Q.P d) *
        (FreeGroup.mk (Q.shift (Q.D d)))⁻¹) := by
  rw [prefixWord, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, ← Q.code_low (Q.shift_lower _),
    code_mk, code_mk, Q.shift_image hd, map_mul, map_inv]

private theorem marker_image (hc : Q.Saturated U t s p u w j) (hchart : Q.Chart U s w j P' D')
    {d : R.X × Bool} (hd : Q.good d) (hn : Q.good (Q.D d)) :
    D' (Q.tok d) = Q.tok (Q.D d) ∧ FreeGroup.mk (P' (Q.tok d)) = wordHom Q.θ
      (wordHom R.f (FreeGroup.mk (Q.shift d)) * FreeGroup.mk (Q.P d) *
        (FreeGroup.mk (Q.shift (Q.D d)))⁻¹) := by
  obtain ⟨l, hl⟩ := Q.raw_marker U hd hn
  have hs : len (levelWeight s w j) (FreeGroup.mk (Q.raw U (Q.tok d).1)) =
      wt (levelWeight s w j) (Q.raw U (Q.tok d).1) := by
    rw [len, FreeGroup.toWord_mk]
    exact (hc.exactWt _ rfl).1
  obtain ⟨p', l', he, hz, hmk, _⟩ := survive_first (Q.nonnegative hc) hs hl
    (Q.prefix_zero hc d) ((Q.pos_iff hc _).mpr (hc.new _))
  obtain ⟨q, hq, hz', hpos⟩ := hchart (Q.tok d) (hc.new _)
  rw [FreeGroup.toWord_mk] at he
  change Q.next U (Q.tok d).1 = _ at hq
  have hcat := hq.symm.trans he
  obtain ⟨h₁, h₂⟩ := first_pos_unique (Q.nonnegative hc) hz' hz ((Q.pos_iff hc _).mpr hpos)
    ((Q.pos_iff hc _).mpr (hc.new _)) hcat
  exact ⟨h₂, (congrArg FreeGroup.mk h₁).trans (hmk.trans (Q.prefix_eq hd))⟩

end MarkerHeads

section Transport

variable {U : R.X → List (Q.Y × Bool)} {t : ℝ} {s : Q.Y → ℕ} {p : ℕ → ℝ} {u w : Q.Y → ℝ}
    {j : ℕ} {P' : Q.Y × Bool → List (Q.Y × Bool)} {D' : Q.Y × Bool → Q.Y × Bool}

private abbrev Join (X : Type) := (X × Bool) × FreeGroup X × (X × Bool)

private def encode (z : Join R.X) : Join Q.Y :=
  (Q.tok z.1, wordHom Q.θ (FreeGroup.mk (Q.shift z.1) * z.2.1 *
    (FreeGroup.mk (Q.shift z.2.2))⁻¹), Q.tok z.2.2)

private theorem encode_degenerate :
    Q.encode (Q.A, Q.gap, Q.B) = (Q.tok Q.A, 1, Q.tok Q.A) := by
  simp [encode, shift, Q.ne.symm, FreeGroup.mk_toWord, ← FreeGroup.one_eq_mk, tok, Q.keyAB]

private theorem good_trace {z : Join R.X} {n : ℕ} (hz : TurnOK R r h z)
    (he : (graphTurn R.toGraphRepresentative Q.P Q.D)^[n] z = (Q.A, Q.gap, Q.B)) :
    Q.good z.1 ∧ Q.good z.2.2 := by
  have hc : ∀ k, ((graphTurn R.toGraphRepresentative Q.P Q.D)^[k] z).1 = Q.D^[k] z.1 ∧
      ((graphTurn R.toGraphRepresentative Q.P Q.D)^[k] z).2.2 = Q.D^[k] z.2.2 := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      exact ⟨congrArg Q.D ih.1, congrArg Q.D ih.2⟩
  have hi := hc n
  rw [he] at hi
  exact ⟨⟨hz.1, n, .inl hi.1.symm⟩, hz.2.1, n, .inr hi.2.symm⟩

private theorem encode_step (hv : Q.Valid U) (hc : Q.Saturated U t s p u w j)
    (hchart : Q.Chart U s w j P' D') {z : Join R.X}
    (hs : Q.good z.1 ∧ Q.good z.2.2)
    (hd : Q.good (Q.D z.1) ∧ Q.good (Q.D z.2.2)) :
    graphTurn (Q.rep hv).toGraphRepresentative P' D' (Q.encode z) =
      Q.encode (graphTurn R.toGraphRepresentative Q.P Q.D z) := by
  obtain ⟨d, g, e⟩ := z
  obtain ⟨hd₁, hp₁⟩ := Q.marker_image hc hchart hs.1 hd.1
  obtain ⟨hd₂, hp₂⟩ := Q.marker_image hc hchart hs.2 hd.2
  refine Prod.ext hd₁ (Prod.ext ?_ hd₂)
  change (FreeGroup.mk (P' (Q.tok d)))⁻¹ * wordHom (Q.next U)
      (wordHom Q.θ (FreeGroup.mk (Q.shift d) * g * (FreeGroup.mk (Q.shift e))⁻¹)) *
      FreeGroup.mk (P' (Q.tok e)) = wordHom Q.θ (FreeGroup.mk (Q.shift (Q.D d)) *
        ((FreeGroup.mk (Q.P d))⁻¹ * wordHom R.f g * FreeGroup.mk (Q.P e)) *
        (FreeGroup.mk (Q.shift (Q.D e)))⁻¹)
  dsimp only at hp₁ hp₂
  rw [hp₁, hp₂, hv.equi, ← map_inv, ← map_mul, ← map_mul, map_mul (wordHom R.f),
    map_mul (wordHom R.f), map_inv (wordHom R.f)]
  congr 1
  group

private theorem encode_iterate (hv : Q.Valid U) (hc : Q.Saturated U t s p u w j)
    (hchart : Q.Chart U s w j P' D') {z : Join R.X} {n : ℕ} (hz : TurnOK R r h z)
    (he : (graphTurn R.toGraphRepresentative Q.P Q.D)^[n] z = (Q.A, Q.gap, Q.B)) :
    (graphTurn (Q.rep hv).toGraphRepresentative P' D')^[n] (Q.encode z) =
      (Q.tok Q.A, 1, Q.tok Q.A) := by
  induction n generalizing z with
  | zero =>
    change z = _ at he
    rw [he]
    exact Q.encode_degenerate
  | succ n ih =>
    have hp := Q.good_trace hz he
    rw [Function.iterate_succ_apply] at he
    have hnext := turnOK_step R Q.down Q.pd hz
    have hq := Q.good_trace hnext he
    let T : Join Q.Y → Join Q.Y := graphTurn (Q.rep hv).toGraphRepresentative P' D'
    change T^[n + 1] (Q.encode z) = _
    rw [Function.iterate_succ_apply]
    exact (congrArg (T^[n]) (Q.encode_step hv hc hchart hp hq)).trans (ih hnext he)

end Transport

private theorem valid {U : R.X → List (Q.Y × Bool)} (hs : Q.Split U) : Q.Valid U := by
  refine ⟨fun x => walk_reduce (Q.raw_walk hs x), ?_, ?_, Q.intertwine hs, ?_, fun _ => Q.onto⟩
  · have hinv : Function.LeftInverse (wordHom Q.back) (wordHom Q.θ) := Q.back_theta
    exact hinv.injective.comp R.inj
  · intro g
    have he := walk_reduce (Q.code_walk (R.based g))
    rwa [← FreeGroup.toWord_mk, code_mk, FreeGroup.mk_toWord] at he
  · rintro (v | i)
    · obtain ⟨p, hp⟩ := R.conn v
      exact ⟨_, Q.code_walk hp⟩
    · obtain ⟨p, hp⟩ := R.conn (dsrc R i.val)
      have he : Walk Q.start Q.finish (.inl (dsrc R i.val)) [(.inr i, true)] (.inr i) := ⟨rfl, rfl⟩
      exact ⟨_, walk_append (Q.code_walk hp) he⟩

section CompareParts

/- The weight of the coded edge of an old letter. -/
private def pb (v : Q.Y → ℝ) (x : R.X) : ℝ := wt v (Q.θ x)

private theorem code_wt (v : Q.Y → ℝ) (l : List (R.X × Bool)) :
    wt v (Q.code l) = wt (Q.pb v) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [show Q.code (a :: l) = Q.code [a] ++ Q.code l from Q.code_app [a] l, wt_append, ih,
      wt_cons]
    congr 1
    rcases a with ⟨x, _ | _⟩ <;> simp [code, dirWord, pb, wt_invRev]

private theorem row_wt {U : R.X → List (Q.Y × Bool)} (hs : Q.Split U) (v : Q.Y → ℝ) (x : R.X) :
    wt (Q.pb v) (R.f x) = wt v (Q.trim (x, true)) + wt v (U x) + wt v (Q.trim (x, false)) := by
  rw [← code_wt, hs x, wt_append, wt_append, wt_invRev]

private theorem up_wt {v : Q.Y → ℝ} (hlow : ∀ a : R.X, r a < h → v (.inl a) = 0)
    {l : List (R.X × Bool)} (hl : ∀ a ∈ l, r a.1 < h) : wt v (Q.up l) = 0 := by
  apply List.sum_eq_zero
  simp only [up, List.map_map, List.mem_map]
  rintro _ ⟨a, ha, rfl⟩
  exact hlow _ (hl a ha)

variable {Q}

private theorem head_wt {v : Q.Y → ℝ} (hlow : ∀ a : R.X, r a < h → v (.inl a) = 0)
    (d : R.X × Bool) : wt v (Q.head d) = if Q.good d then v (.inr (Q.key d)) else 0 := by
  unfold head
  split_ifs with hd
  · rw [wt_append, wt_invRev, Q.up_wt hlow (Q.shift_lower d)]
    simp [tok, wt]
  · rfl

private theorem trim_wt {v : Q.Y → ℝ} (hlow : ∀ a : R.X, r a < h → v (.inl a) = 0)
    (d : R.X × Bool) : wt v (Q.trim d) = if Q.good d then
      wt v (Q.head (Q.D d)) + (if Q.selected d then v (.inl Q.c.1) else 0) else 0 := by
  by_cases hd : Q.good d
  · obtain ⟨_, _, hp, _⟩ := Q.pd _ hd.1
    rw [trim, ite_eq_left hd, ite_eq_left hd, Q.code_low hp, wt_append, wt_append,
      Q.up_wt hlow hp, zero_add]
    congr 1
    split_ifs <;> simp [wt, old]
  · simp [trim, hd, wt]

private theorem trim_key_wt {v : Q.Y → ℝ} (hlow : ∀ a : R.X, r a < h → v (.inl a) = 0)
    {d : R.X × Bool} (hd : Q.good d) : wt v (Q.trim d) = wt v (Q.trim (Q.key d).val) := by
  by_cases hb : d = Q.B
  · subst hb
    rw [Q.keyAB, Q.key_eq Q.goodA Q.ne.symm, trim_wt hlow, trim_wt hlow, ite_eq_left Q.goodB,
      ite_eq_left Q.goodA, ite_eq_left Q.selB, ite_eq_left Q.selA, Q.db, Q.da]
  · rw [Q.key_eq hd hb]

private theorem pb_eq {v : Q.Y → ℝ} (hlow : ∀ a : R.X, r a < h → v (.inl a) = 0) (x : R.X) :
    Q.pb v x = v (.inl x) + ((if Q.good (x, true) then v (.inr (Q.key (x, true))) else 0) +
      (if Q.good (x, false) then v (.inr (Q.key (x, false))) else 0)) := by
  rw [pb, θ, wt_append, wt_append, wt_invRev, head_wt hlow, head_wt hlow]
  simp only [wt, old, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

private theorem pb_off {v : Q.Y → ℝ} {x : R.X} (hx : r x ≠ h) : Q.pb v x = v (.inl x) := by
  rw [pb, θ, Q.head_off (a := (x, true)) hx, Q.head_off (a := (x, false)) hx]
  simp [wt, old]

private theorem row_raw {U : R.X → List (Q.Y × Bool)} (hs : Q.Split U) {v : Q.Y → ℝ}
    (hlow : ∀ a : R.X, r a < h → v (.inl a) = 0) (x : R.X) :
    wt (Q.pb v) (R.f x) = wt v (Q.raw U (.inl x)) +
      ((if Q.good (x, true) then wt v (Q.raw U (.inr (Q.key (x, true)))) else 0) +
       (if Q.good (x, false) then wt v (Q.raw U (.inr (Q.key (x, false)))) else 0)) := by
  rw [Q.row_wt hs]
  have e : ∀ b, wt v (Q.trim (x, b)) =
      if Q.good (x, b) then wt v (Q.raw U (.inr (Q.key (x, b)))) else 0 := by
    intro b
    split_ifs with hd
    · exact trim_key_wt hlow hd
    · simp [trim, hd, wt]
  rw [e, e]
  simp only [raw]
  ring

private theorem row_off {U : R.X → List (Q.Y × Bool)} (hs : Q.Split U) {v : Q.Y → ℝ} {x : R.X}
    (hx : r x ≠ h) : wt (Q.pb v) (R.f x) = wt v (Q.raw U (.inl x)) := by
  rw [Q.row_wt hs, Q.trim_off (a := (x, true)) hx, Q.trim_off (a := (x, false)) hx]
  simp [wt, raw]

private theorem next_le {U : R.X → List (Q.Y × Bool)} {v : Q.Y → ℝ} (hv : ∀ y, 0 ≤ v y)
    (y : Q.Y) : wt v (Q.next U y) ≤ wt v (Q.raw U y) :=
  wt_sublist hv (FreeGroup.Red.sublist FreeGroup.reduce.red)

variable (Q) in
private theorem head_grade (d : R.X × Bool) : ∀ a ∈ Q.head d, Q.grade a.1 ≤ r d.1 := by
  intro a ha
  unfold head at ha
  split_ifs at ha with hd
  · rw [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · simp only [FreeGroup.invRev, up, List.mem_reverse, List.mem_map] at ha
      obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := ha
      have := Q.shift_lower d b hb
      have := hd.1
      simp only [old, grade]
      omega
    · simp [tok, grade, hd.1]
  · simp at ha

variable (Q) in
private theorem theta_grade (y : R.X) : ∀ a ∈ Q.θ y, Q.grade a.1 ≤ r y := by
  intro a ha
  simp only [θ, List.mem_append, List.mem_singleton] at ha
  rcases ha with (ha | rfl) | ha
  · exact Q.head_grade (y, true) a ha
  · simp [old, grade]
  · simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact Q.head_grade (y, false) b hb

variable (Q) in
private theorem code_grade (l : List (R.X × Bool)) :
    ∀ a ∈ Q.code l, ∃ e ∈ l, Q.grade a.1 ≤ r e.1 := by
  intro a ha
  obtain ⟨e, he, ha⟩ := List.mem_flatMap.mp ha
  refine ⟨e, he, ?_⟩
  unfold dirWord at ha
  split_ifs at ha
  · exact Q.theta_grade e.1 a ha
  · simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact Q.theta_grade e.1 b hb

private theorem raw_grade {U : R.X → List (Q.Y × Bool)} (hs : Q.Split U) (y : Q.Y) :
    ∀ a ∈ Q.raw U y, Q.grade a.1 ≤ Q.grade y := by
  intro a ha
  cases y with
  | inl x =>
    have hm : a ∈ Q.code (R.f x) := by
      rw [hs x]
      exact List.mem_append_left _ (List.mem_append_right _ ha)
    obtain ⟨e, he, hle⟩ := Q.code_grade _ a hm
    exact hle.trans (Q.down x e he)
  | inr i =>
    have hal := Q.trim_allowed i.1 a ha
    rcases a with ⟨x | j, b⟩
    · simp only [Allowed] at hal
      change r x ≤ h
      rcases hal with h1 | h1
      · exact h1.le
      · have hc := Q.c_level
        rw [← h1] at hc
        exact hc.le
    · simp [grade]

private theorem next_down {U : R.X → List (Q.Y × Bool)} (hs : Q.Split U) :
    ∀ y z, incidence (Q.next U) y z ≠ 0 → Q.grade z ≤ Q.grade y := by
  intro y z hyz
  have occ : ∀ {A : Type} [DecidableEq A] (f : A → List (A × Bool)) (x y : A),
      incidence f x y ≠ 0 → y ∈ (f x).map Prod.fst :=
    fun _ _ _ ht => List.count_pos_iff.mp (Nat.pos_of_ne_zero ht)
  have hz := occ _ _ _ hyz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
  have hsub : (Q.next U y).Sublist (Q.raw U y) := FreeGroup.Red.sublist FreeGroup.reduce.red
  exact raw_grade hs y a (hsub.subset ha)

private theorem pb_zero {v : Q.Y → ℝ} (hv : ∀ y, 0 ≤ v y) {k : ℕ}
    (hz : ∀ y, Q.grade y < k → v y = 0) {x : R.X} (hx : r x < k) : Q.pb v x = 0 :=
  (wt_eq_zero hv).mpr fun a ha => hz _ ((Q.theta_grade x a ha).trans_lt hx)

private theorem pb_ge_old {v : Q.Y → ℝ} (hv : ∀ y, 0 ≤ v y) (x : R.X) :
    v (.inl x) ≤ Q.pb v x := by
  rw [pb, θ, wt_append, wt_append]
  have h1 := wt_nonneg hv (Q.head (x, true))
  have h2 := wt_nonneg hv (FreeGroup.invRev (Q.head (x, false)))
  simp only [wt, old, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1 h2 ⊢
  linarith

private theorem pb_ge_tok {v : Q.Y → ℝ} (hv : ∀ y, 0 ≤ v y) {d : R.X × Bool} (hd : Q.good d) :
    v (.inr (Q.key d)) ≤ Q.pb v d.1 := by
  have hh : v (.inr (Q.key d)) ≤ wt v (Q.head d) := by
    rw [head, ite_eq_left hd, wt_append]
    have := wt_nonneg hv (FreeGroup.invRev (Q.up (Q.shift d)))
    simp only [wt, tok, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] at this ⊢
    linarith
  rcases d with ⟨x, _ | _⟩
  · rw [pb, θ, wt_append, wt_append, wt_invRev]
    have h1 := wt_nonneg hv (Q.head (x, true))
    have h2 := wt_nonneg hv [Q.old (x, true)]
    linarith
  · rw [pb, θ, wt_append, wt_append]
    have h1 := wt_nonneg hv (FreeGroup.invRev (Q.head (x, false)))
    have h2 := wt_nonneg hv [Q.old (x, true)]
    linarith

private theorem pb_pos {v : Q.Y → ℝ} (hv : ∀ y, 0 ≤ v y) {z : Q.Y} (hvz : 0 < v z) :
    ∃ x, r x = Q.grade z ∧ 0 < Q.pb v x := by
  cases z with
  | inl x0 => exact ⟨x0, rfl, hvz.trans_le (pb_ge_old hv x0)⟩
  | inr i =>
    refine ⟨i.1.1, i.2.1.1, ?_⟩
    have := pb_ge_tok (Q := Q) hv i.2.1
    rw [Q.keys] at this
    exact hvz.trans_le this

/- The Perron weights of a level of positive factor of the new map. -/
private theorem lw_props {U : R.X → List (Q.Y × Bool)} (hs : Q.Split U) {s : Q.Y → ℕ}
    {p' : ℕ → ℝ} {u' w' : Q.Y → ℝ} (hc' : Levels (incidence (Q.next U)) s p' u' w') (z : Q.Y)
    (hz : 0 < p' (s z)) :
    (∀ y, 0 ≤ levelWeight s w' (s z) y) ∧ 0 < levelWeight s w' (s z) z ∧
      (∀ y, Q.grade y < Q.grade z → levelWeight s w' (s z) y = 0) ∧
      (∀ y, p' (s z) * levelWeight s w' (s z) y ≤ wt (levelWeight s w' (s z)) (Q.next U y)) := by
  classical
  let v := levelWeight s w' (s z)
  have hv : ∀ i, 0 ≤ v i := levelWeight_nonneg hc'.wpos (s z)
  refine ⟨hv, by simpa [v, levelWeight] using hc'.wpos z, ?_, ?_⟩
  · intro i hi
    have hr : s i ≠ s z := by
      intro he
      have h₁ := level_closed hc' i (by rwa [he]) {y | Q.grade y ≤ Q.grade i} (le_refl (Q.grade i))
        (fun a ha b _ hab => (next_down hs a b hab).trans ha) z he.symm
      exact hi.not_ge h₁
    simp [levelWeight, hr]
  · intro i
    change p' (s z) * v i ≤ wt v (Q.next U i)
    by_cases he : s i = s z
    · have hi := hc'.right i
      rw [he] at hi
      have he' : v i = w' i := by simp [v, levelWeight, he]
      rw [he', ← hi, wt_eq_sum, Finset.sum_filter]
      exact le_of_eq (Finset.sum_congr rfl fun y _ => by
        simp only [v, levelWeight]; split_ifs <;> simp [incidence])
    · have hi : v i = 0 := by simp [v, levelWeight, he]
      rw [hi, mul_zero]
      exact wt_nonneg hv _

/- Spectral comparison: a level of the new map of positive factor has factor at most the old
factor of its grade, with the equality case for its Perron weights. -/
private theorem level_cmp {U : R.X → List (Q.Y × Bool)} (hs : Q.Split U) {p : ℕ → ℝ}
    {u w : R.X → ℝ} (hc : Levels (incidence R.f) r p u w) {s : Q.Y → ℕ} {p' : ℕ → ℝ}
    {u' w' : Q.Y → ℝ} (hc' : Levels (incidence (Q.next U)) s p' u' w') (z : Q.Y)
    (hz : 0 < p' (s z)) :
    p' (s z) ≤ p (Q.grade z) ∧ (p' (s z) = p (Q.grade z) → ∀ x, r x = Q.grade z →
      wt (Q.pb (levelWeight s w' (s z))) (R.f x) =
        p' (s z) * Q.pb (levelWeight s w' (s z)) x) := by
  obtain ⟨hv, hvz, hzero, hb⟩ := lw_props hs hc' z hz
  set v := levelWeight s w' (s z)
  have hlow : Q.grade z = h → ∀ a : R.X, r a < h → v (.inl a) = 0 := fun hk a ha =>
    hzero _ (show r a < Q.grade z by rw [hk]; exact ha)
  have hpb0 : ∀ x, 0 ≤ Q.pb v x := fun x => wt_nonneg hv _
  have hlowk : ∀ x : R.X, r x < Q.grade z → Q.pb v x = 0 := fun x hx => pb_zero hv hzero hx
  have hbound : ∀ x, r x = Q.grade z → p' (s z) * Q.pb v x ≤ wt (Q.pb v) (R.f x) := by
    intro x hx
    by_cases hxh : r x = h
    · have hl := hlow (hx ▸ hxh)
      rw [pb_eq hl, row_raw hs hl]
      have e1 := (hb (.inl x)).trans (next_le hv (.inl x))
      have e2 : ∀ b, p' (s z) * (if Q.good (x, b) then v (.inr (Q.key (x, b))) else 0) ≤
          (if Q.good (x, b) then wt v (Q.raw U (.inr (Q.key (x, b)))) else 0) := by
        intro b
        split_ifs
        · exact (hb _).trans (next_le hv _)
        · simp
      rw [mul_add, mul_add]
      linarith [e2 true, e2 false]
    · rw [pb_off hxh, row_off hs hxh]
      exact (hb (.inl x)).trans (next_le hv (.inl x))
  exact compare_level hc hpb0 hlowk (pb_pos hv hvz) hbound

/- Equality case at the grade of the fork: every row of that grade is exact for the Perron
weights of a level of factor `t`. -/
private theorem exact_h {U : R.X → List (Q.Y × Bool)} (hs : Q.Split U) {p : ℕ → ℝ}
    {u w : R.X → ℝ} (hc : Levels (incidence R.f) r p u w) {t : ℝ} (hp : p h = t)
    {s : Q.Y → ℕ} {p' : ℕ → ℝ} {u' w' : Q.Y → ℝ} (hc' : Levels (incidence (Q.next U)) s p' u' w')
    (z : Q.Y) (hzh : Q.grade z = h) (hzt : p' (s z) = t) (ht : 0 < t) :
    ∀ y, Q.grade y = h →
      wt (levelWeight s w' (s z)) (Q.next U y) = wt (levelWeight s w' (s z)) (Q.raw U y) ∧
      wt (levelWeight s w' (s z)) (Q.raw U y) = t * levelWeight s w' (s z) y := by
  have hz : 0 < p' (s z) := hzt ▸ ht
  obtain ⟨hv, -, hzero, hb⟩ := lw_props hs hc' z hz
  obtain ⟨-, heq⟩ := level_cmp hs hc hc' z hz
  set v := levelWeight s w' (s z)
  rw [hzh, hp] at heq
  have heq' := heq hzt
  rw [hzt] at hb heq'
  have hlow : ∀ a : R.X, r a < h → v (.inl a) = 0 := fun a ha =>
    hzero _ (show r a < Q.grade z by rw [hzh]; exact ha)
  have dec : ∀ x, r x = h →
      (wt v (Q.next U (.inl x)) = wt v (Q.raw U (.inl x)) ∧
        wt v (Q.raw U (.inl x)) = t * v (.inl x)) ∧
      ∀ b, Q.good (x, b) →
        wt v (Q.next U (.inr (Q.key (x, b)))) = wt v (Q.raw U (.inr (Q.key (x, b)))) ∧
        wt v (Q.raw U (.inr (Q.key (x, b)))) = t * v (.inr (Q.key (x, b))) := by
    intro x hx
    have he := heq' x hx
    rw [pb_eq hlow, row_raw hs hlow] at he
    have a1 := hb (.inl x)
    have a2 := next_le (U := U) hv (.inl x)
    have c : ∀ b, (t * (if Q.good (x, b) then v (.inr (Q.key (x, b))) else 0) ≤
        (if Q.good (x, b) then wt v (Q.next U (.inr (Q.key (x, b)))) else 0)) ∧
        ((if Q.good (x, b) then wt v (Q.next U (.inr (Q.key (x, b)))) else 0) ≤
          (if Q.good (x, b) then wt v (Q.raw U (.inr (Q.key (x, b)))) else 0)) := by
      intro b
      split_ifs
      · exact ⟨hb _, next_le hv _⟩
      · simp
    obtain ⟨c1, c2⟩ := c true
    obtain ⟨d1, d2⟩ := c false
    rw [mul_add, mul_add] at he
    have t1 : (if Q.good (x, true) then wt v (Q.raw U (.inr (Q.key (x, true)))) else 0) =
        t * (if Q.good (x, true) then v (.inr (Q.key (x, true))) else 0) := by linarith
    have t1' : (if Q.good (x, true) then wt v (Q.next U (.inr (Q.key (x, true)))) else 0) =
        (if Q.good (x, true) then wt v (Q.raw U (.inr (Q.key (x, true)))) else 0) := by linarith
    have t2 : (if Q.good (x, false) then wt v (Q.raw U (.inr (Q.key (x, false)))) else 0) =
        t * (if Q.good (x, false) then v (.inr (Q.key (x, false))) else 0) := by linarith
    have t2' : (if Q.good (x, false) then wt v (Q.next U (.inr (Q.key (x, false)))) else 0) =
        (if Q.good (x, false) then wt v (Q.raw U (.inr (Q.key (x, false)))) else 0) := by
      linarith
    refine ⟨⟨by linarith, by linarith⟩, fun b hgb => ?_⟩
    cases b
    · simp only [ite_eq_left hgb] at t2 t2'
      exact ⟨t2', t2⟩
    · simp only [ite_eq_left hgb] at t1 t1'
      exact ⟨t1', t1⟩
  intro y hy
  cases y with
  | inl x => exact (dec x hy).1
  | inr i =>
    have hg : Q.good (i.1.1, i.1.2) := i.2.1
    have := (dec i.1.1 i.2.1.1).2 i.1.2 hg
    simpa only [Prod.mk.eta, Q.keys] using this

/- In a level of factor `t` at the grade of the fork, every new letter carries positive Perron
weight, so all new letters lie in that level. -/
private theorem markers {U : R.X → List (Q.Y × Bool)} (hs : Q.Split U) {p : ℕ → ℝ}
    {u w : R.X → ℝ} (hc : Levels (incidence R.f) r p u w) {t : ℝ} (hp : p h = t)
    {s : Q.Y → ℕ} {p' : ℕ → ℝ} {u' w' : Q.Y → ℝ} (hc' : Levels (incidence (Q.next U)) s p' u' w')
    (z : Q.Y) (hzh : Q.grade z = h) (hzt : p' (s z) = t) (ht : 0 < t) :
    ∀ i : Q.I, s (.inr i) = s z := by
  have hz : 0 < p' (s z) := hzt ▸ ht
  obtain ⟨hv, hvz, hzero, -⟩ := lw_props hs hc' z hz
  have hex := exact_h hs hc hp hc' z hzh hzt ht
  obtain ⟨-, heq⟩ := level_cmp hs hc hc' z hz
  set v := levelWeight s w' (s z)
  rw [hzh, hp] at heq
  have heq' := heq hzt
  rw [hzt] at heq'
  have hlow : ∀ a : R.X, r a < h → v (.inl a) = 0 := fun a ha =>
    hzero _ (show r a < Q.grade z by rw [hzh]; exact ha)
  have E1 : ∀ d, Q.good d → t * v (.inr (Q.key d)) =
      (if Q.good (Q.D d) then v (.inr (Q.key (Q.D d))) else 0) +
        (if Q.selected d then v (.inl Q.c.1) else 0) := by
    intro d hd
    rw [← (hex (.inr (Q.key d)) rfl).2]
    change wt v (Q.trim (Q.key d).val) = _
    rw [← trim_key_wt hlow hd, trim_wt hlow, ite_eq_left hd, head_wt hlow]
  have hA : 0 < v (.inr (Q.key Q.A)) := by
    by_contra hneg
    have h0 : v (.inr (Q.key Q.A)) = 0 := le_antisymm (not_lt.mp hneg) (hv _)
    have hall : ∀ n d, Q.good d → Q.selected (Q.D^[n] d) → v (.inr (Q.key d)) = 0 := by
      intro n
      induction n with
      | zero =>
        intro d _ hsel
        rw [Function.iterate_zero_apply] at hsel
        rw [Q.key_selected hsel]; exact h0
      | succ n ih =>
        intro d hd hsel
        by_cases hs' : Q.selected d
        · rw [Q.key_selected hs']; exact h0
        · have hgD := Q.good_next hd hs'
          have hih := ih (Q.D d) hgD (by rwa [Function.iterate_succ_apply] at hsel)
          have e := E1 d hd
          rw [ite_eq_left hgD, hih, ite_eq_right hs', add_zero] at e
          exact (mul_eq_zero.mp e).resolve_left ht.ne'
    have hmark : ∀ d, Q.good d → v (.inr (Q.key d)) = 0 := fun d hd => by
      obtain ⟨n, hn⟩ := hd.2
      exact hall n d hd hn
    have hc0 : v (.inl Q.c.1) = 0 := by
      have e := E1 Q.A Q.goodA
      rw [h0, mul_zero, ite_eq_left Q.selA] at e
      have h1 := hv (.inl Q.c.1)
      have h2 : 0 ≤ (if Q.good (Q.D Q.A) then v (.inr (Q.key (Q.D Q.A))) else 0) := by
        split_ifs
        · exact hv _
        · exact le_rfl
      linarith
    have hsub : ∀ x, r x = h → ∑ y, (incidence R.f x y : ℝ) * Q.pb v y ≤ t * Q.pb v x := by
      intro x hx
      rw [← heq' x hx, wt_eq_sum]
      exact le_rfl
    rcases canon_sub hc ht (Q.pb v) (fun x => wt_nonneg hv _) hp hsub with h0' | hpos
    · obtain ⟨x, hx, hpx⟩ := pb_pos (Q := Q) hv hvz
      rw [hzh] at hx
      exact hpx.ne' (h0' x hx)
    · have hcp := hpos Q.c.1 Q.c_level
      rw [pb_eq hlow, hc0] at hcp
      have m : ∀ b, (if Q.good (Q.c.1, b) then v (.inr (Q.key (Q.c.1, b))) else 0) = 0 := by
        intro b
        split_ifs with hg
        · exact hmark _ hg
        · rfl
      rw [m true, m false] at hcp
      simp at hcp
  have hpos : ∀ n d, Q.good d → Q.selected (Q.D^[n] d) → 0 < v (.inr (Q.key d)) := by
    intro n
    induction n with
    | zero =>
      intro d _ hsel
      rw [Function.iterate_zero_apply] at hsel
      rw [Q.key_selected hsel]; exact hA
    | succ n ih =>
      intro d hd hsel
      by_cases hs' : Q.selected d
      · rw [Q.key_selected hs']; exact hA
      · have hgD := Q.good_next hd hs'
        have hih := ih (Q.D d) hgD (by rwa [Function.iterate_succ_apply] at hsel)
        have e := E1 d hd
        rw [ite_eq_left hgD, ite_eq_right hs', add_zero] at e
        have : 0 < t * v (.inr (Q.key d)) := by rw [e]; exact hih
        exact (mul_pos_iff_of_pos_left ht).mp this
  intro i
  obtain ⟨n, hn⟩ := i.2.1.2
  have hi := hpos n i.1 i.2.1 hn
  rw [Q.keys] at hi
  by_contra hne
  simp [v, levelWeight, hne] at hi

end CompareParts

/- Either the affected grade contributes no new top letters, or its top letters all lie
on the same level, distinguished by the common new edge at the fork. -/
private theorem compare {U : R.X → List (Q.Y × Bool)} (hs : Q.Split U) {t : ℝ} (ht : 0 < t)
    {p u w} (hc : Levels (incidence R.f) r p u w) (hle : ∀ x, p (r x) ≤ t) (hp : p h = t) :
    (∃ m, Cert (incidence (Q.next U)) t m ∧
      m + (Finset.univ.filter fun x => r x = h).card ≤ topCount r p t) ∨
    ∃ s p' u' w' j, Q.Saturated U t s p' u' w' j ∧
      topCount s p' t + (Finset.univ.filter fun x => r x = h).card ≤
        topCount r p t + (Finset.univ.filter fun x => s x = j).card := by
  classical
  obtain ⟨s, p', u', w', hc'⟩ :=
    Matrix.exists_perronFrobeniusLevels (Matrix.of (incidence (Q.next U)))
  have hgr : ∀ z, p (Q.grade z) ≤ t := by
    rintro (x | i)
    · exact hle x
    · exact hp.le
  have hle' : ∀ z, p' (s z) ≤ t := by
    intro z
    rcases (hc'.nonneg (s z)).eq_or_lt with he | hpos
    · rw [← he]; exact ht.le
    · exact (level_cmp hs hc hc' z hpos).1.trans (hgr z)
  have htop : ∀ z, p' (s z) = t → p (Q.grade z) = t := by
    intro z hz
    exact le_antisymm (hgr z) (hz ▸ (level_cmp hs hc hc' z (hz ▸ ht)).1)
  let S := Finset.univ.filter fun x : R.X => p (r x) = t ∧ r x ≠ h
  let T := Finset.univ.filter fun x : R.X => r x = h
  have hdis : Disjoint S T := by
    rw [Finset.disjoint_left]
    exact fun _ hi hj => (Finset.mem_filter.mp hi).2.2 (Finset.mem_filter.mp hj).2
  have hST : (S ∪ T).card ≤ topCount r p t := by
    apply Finset.card_le_card
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hx with h1 | h1
    · exact (Finset.mem_filter.mp h1).2.1
    · rw [(Finset.mem_filter.mp h1).2]; exact hp
  have hunion := Finset.card_union_of_disjoint hdis
  have hold (y : Q.Y) (hyt : p' (s y) = t) (hyh : Q.grade y ≠ h) : y ∈ S.image Sum.inl := by
    cases y with
    | inr i => exact (hyh rfl).elim
    | inl x =>
      exact Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop (.inl x) hyt, hyh⟩)
  by_cases hJ : ∃ z, Q.grade z = h ∧ p' (s z) = t
  · obtain ⟨z, hzh, hzt⟩ := hJ
    right
    refine ⟨s, p', u', w', s z, ⟨hc', hle', hzt, ?_, markers hs hc hp hc' z hzh hzt ht,
      exact_h hs hc hp hc' z hzh hzt ht⟩, ?_⟩
    · intro y hy
      exact (lw_props hs hc' z (hzt ▸ ht)).2.2.1 y (by rw [hzh]; exact hy)
    · have hsub : (Finset.univ.filter fun y => p' (s y) = t) ⊆
          S.image Sum.inl ∪ Finset.univ.filter fun y => s y = s z := by
        intro y hy
        have hyt := (Finset.mem_filter.mp hy).2
        by_cases hys : s y = s z
        · exact Finset.mem_union_right _ (by simp [hys])
        · have hyh : Q.grade y ≠ h := by
            intro hyh
            let i0 : Q.I := ⟨Q.A, Q.goodA, Q.ne.symm⟩
            have e1 := markers hs hc hp hc' z hzh hzt ht i0
            have e2 := markers hs hc hp hc' y hyh hyt ht i0
            exact hys (e2.symm.trans e1)
          exact Finset.mem_union_left _ (hold y hyt hyh)
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have himg : (S.image Sum.inl : Finset Q.Y).card ≤ S.card := Finset.card_image_le
      change (Finset.univ.filter fun y => p' (s y) = t).card + T.card ≤ topCount r p t + _
      omega
  · left
    refine ⟨_, cert_of_canon hc' hle' ht, ?_⟩
    have hsub : (Finset.univ.filter fun y => p' (s y) = t) ⊆ S.image Sum.inl := by
      intro y hy
      have hyt := (Finset.mem_filter.mp hy).2
      exact hold y hyt fun hyh => hJ ⟨y, hyh, hyt⟩
    have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
    change _ + T.card ≤ _
    omega

/- The turn of a seed survives in the new image of its host letter: its two directions become
the markers of their cuts, joined by the image of the old gap slid along the cut paths. -/
private theorem liftSeed {U : R.X → List (Q.Y × Bool)} (hs : Q.Split U)
    {t : ℝ} {s p' u' w' j} (hsat : Q.Saturated U t s p' u' w' j)
    {x : R.X} (hx : r x = h) {p l q : List (R.X × Bool)} {a b : R.X × Bool}
    (he : R.f x = p ++ a :: (l ++ b :: q)) (hl : ∀ i ∈ l, r i.1 < h)
    (ha : Q.good (dflip a)) (hb : Q.good b) :
    s (.inl x) = j ∧ ∃ p' l' q', Q.next U (.inl x) =
      p' ++ dflip (Q.tok (dflip a)) :: (l' ++ Q.tok b :: q') ∧
      wt (levelWeight s w' j) l' = 0 ∧
      FreeGroup.mk l' = wordHom Q.θ (FreeGroup.mk (Q.shift (dflip a)) *
        FreeGroup.mk l * (FreeGroup.mk (Q.shift b))⁻¹) := by
  have hw0 := Q.nonnegative hsat
  have htok : ∀ d, 0 < levelWeight s w' j (Q.tok d).1 :=
    fun d => (Q.pos_iff hsat _).mpr (hsat.new (Q.key d))
  have hha : FreeGroup.invRev (Q.head (dflip a)) =
      dflip (Q.tok (dflip a)) :: Q.up (Q.shift (dflip a)) := by
    rw [head, ite_eq_left ha, FreeGroup.invRev_append, FreeGroup.invRev_invRev]
    rfl
  have hhb : Q.head b = FreeGroup.invRev (Q.up (Q.shift b)) ++ [Q.tok b] := by
    rw [head, ite_eq_left hb]
  set Mid := Q.up (Q.shift (dflip a)) ++ Q.up l ++ FreeGroup.invRev (Q.up (Q.shift b)) with hMid
  set Pre := Q.code p ++ Q.head a ++ [Q.old a] with hPre
  set Post := [Q.old b] ++ FreeGroup.invRev (Q.head (dflip b)) ++ Q.code q with hPost
  have hcode : Q.code (R.f x) = Pre ++ dflip (Q.tok (dflip a)) :: (Mid ++ Q.tok b :: Post) := by
    rw [he, show p ++ a :: (l ++ b :: q) = p ++ [a] ++ l ++ [b] ++ q by simp,
      code_app, code_app, code_app, code_app, code_dir, code_dir, Q.code_low hl, hha, hhb]
    simp only [hPre, hMid, hPost, List.append_assoc, List.cons_append,
      List.nil_append]
  have hn1 : ¬ Q.Allowed (dflip (Q.tok (dflip a))) := by simp [Allowed, tok, dflip]
  have hn2 : ¬ Q.Allowed (dflip (Q.tok b)) := by simp [Allowed, tok, dflip]
  have hsx := hs x
  -- the left trim stops before the first token
  obtain ⟨Pre', hPre'⟩ : Q.trim (x, true) <+: Pre := by
    refine Q.trim_before (q := Mid ++ Q.tok b :: Post) ?_ hn1
    rw [← hcode, hsx]
    exact ⟨U x ++ FreeGroup.invRev (Q.trim (x, false)), by simp⟩
  -- the right trim stops after the second token
  obtain ⟨Post', hPost'⟩ : Q.trim (x, false) <+: FreeGroup.invRev Post := by
    refine Q.trim_before (q := FreeGroup.invRev Mid ++ Q.tok (dflip a) :: FreeGroup.invRev Pre)
      ?_ hn2
    have h1 : FreeGroup.invRev (Q.code (R.f x)) = Q.trim (x, false) ++
        (FreeGroup.invRev (U x) ++ FreeGroup.invRev (Q.trim (x, true))) := by
      rw [hsx]; simp [FreeGroup.invRev_append, FreeGroup.invRev_invRev]
    have h2 : FreeGroup.invRev (Q.code (R.f x)) = FreeGroup.invRev Post ++
        dflip (Q.tok b) :: (FreeGroup.invRev Mid ++ Q.tok (dflip a) :: FreeGroup.invRev Pre) := by
      rw [hcode]
      simp [FreeGroup.invRev, dflip]
    rw [← h2, h1]
    exact ⟨_, rfl⟩
  have hU : U x =
      Pre' ++ dflip (Q.tok (dflip a)) :: (Mid ++ Q.tok b :: FreeGroup.invRev Post') := by
    have hP : Post = FreeGroup.invRev Post' ++ FreeGroup.invRev (Q.trim (x, false)) := by
      rw [← FreeGroup.invRev_invRev (L₁ := Post), ← hPost', FreeGroup.invRev_append]
    rw [hcode, ← hPre', hP] at hsx
    have := hsx.symm
    simp only [List.append_assoc] at this
    have h3 := List.append_cancel_left this
    apply List.append_cancel_right (bs := FreeGroup.invRev (Q.trim (x, false)))
    simpa using h3
  have hlen : len (levelWeight s w' j) (FreeGroup.mk (U x)) = wt (levelWeight s w' j) (U x) := by
    have e := (hsat.exactWt (.inl x) hx).1
    change wt _ (FreeGroup.reduce (U x)) = wt _ (U x) at e
    rw [len, FreeGroup.toWord_mk, e]
  have hM : wt (levelWeight s w' j) Mid = 0 := by
    rw [hMid, wt_append, wt_append, wt_invRev, Q.old_zero hsat (Q.shift_lower _),
      Q.old_zero hsat hl, Q.old_zero hsat (Q.shift_lower _)]
    ring
  obtain ⟨A', M', B', hred, hM', -, hmk, -⟩ := survive_pair hw0 hlen hU
    (by simpa [dflip] using htok (dflip a)) (htok b) hM
  refine ⟨?_, A', M', B', ?_, hM', ?_⟩
  · have e := (hsat.exactWt (.inl x) hx).2
    change wt _ (U x) = t * levelWeight s w' j (.inl x) at e
    have hpos : 0 < wt (levelWeight s w' j) (U x) := by
      rw [hU]
      have := htok b
      simp only [wt_append, wt_cons]
      linarith [wt_nonneg hw0 Pre', wt_nonneg hw0 Mid,
        wt_nonneg hw0 (FreeGroup.invRev Post'), hw0 (dflip (Q.tok (dflip a))).1]
    by_contra hne
    have : levelWeight s w' j (.inl x) = 0 := by simp [levelWeight, hne]
    rw [this, mul_zero] at e
    linarith
  · change FreeGroup.reduce (U x) = _
    rw [← FreeGroup.toWord_mk, hred]
  · rw [hmk, hMid, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk,
      ← Q.code_low (Q.shift_lower _), ← Q.code_low hl, ← Q.code_low (Q.shift_lower _),
      Q.code_mk, Q.code_mk, Q.code_mk, map_mul, map_mul, map_inv]

private theorem transfer {U : R.X → List (Q.Y × Bool)} (hs : Q.Split U) (hv : Q.Valid U)
    {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : Q.Seed n) {s p' u' w' j}
    (hsat : Q.Saturated U t s p' u' w' j) :
    Failure (Q.rep hv) t s p' u' w' j n := by
  obtain ⟨x, hx, p, a, l, b, q, he, hl, hz, hd⟩ := hn
  obtain ⟨ha, hb⟩ := Q.good_trace hz hd
  obtain ⟨hx', p₁, l₁, q₁, he₁, hl₁, hm⟩ := Q.liftSeed hs hsat hx he hl ha hb
  obtain ⟨P', D', hchart⟩ := Q.chart_exists hsat ht
  refine ⟨hsat.canon, hsat.le, hsat.eq, ?_, P', D', hchart, .inl x, hx', p₁,
    dflip (Q.tok (dflip a)), l₁, Q.tok b, q₁, he₁, hsat.new _, hl₁, hsat.new _,
    Q.tok Q.A, ?_⟩
  · intro i
    change FreeGroup.IsReduced (FreeGroup.reduce (Q.raw U i))
    rw [← FreeGroup.toWord_mk]
    exact FreeGroup.isReduced_toWord
  · let T : Join Q.Y → Join Q.Y := graphTurn (Q.rep hv).toGraphRepresentative P' D'
    exact (congrArg (fun g => T^[n] (Q.tok (dflip a), g, Q.tok b)) hm).trans
      (Q.encode_iterate hv hsat hchart hz hd)

end Fork
end

-- If some representative fails at depth `k + 1` at a level of largest factor `t > 0`, then some
-- representative has a certificate that lowers the top count by at least the size of the level, or
-- some representative fails at depth `k` with no more top letters outside the affected level.
public theorem unfold_step (R : Rep φ K) {t : ℝ} (ht : 0 < t) {r p u w} {h k : ℕ}
    (hf : Failure R t r p u w h (k + 1)) :
    (∃ R' : Rep φ K, ∃ m', Cert (incidence R'.f) t m' ∧
        m' + (Finset.univ.filter fun x => r x = h).card ≤ topCount r p t) ∨
    ∃ (R' : Rep φ K) (r' : R'.X → ℕ) (p' : ℕ → ℝ) (u' w' : R'.X → ℝ) (h' : ℕ),
      Failure R' t r' p' u' w' h' k ∧
      topCount r' p' t + (Finset.univ.filter fun x => r x = h).card ≤
        topCount r p t + (Finset.univ.filter fun x => r' x = h').card := by
  rcases Fork.extract hf with h' | ⟨Q, hn⟩
  · exact .inr ⟨R, r, p, u, w, h, h', le_rfl⟩
  obtain ⟨U, hs⟩ := Q.cut
  have hv := Q.valid hs
  rcases Q.compare hs ht hf.1 hf.2.1 hf.2.2.1 with ⟨m, hm, hl⟩ | ⟨s, p', u', w', j, hsat, hl⟩
  · exact .inl ⟨Q.rep hv, m, hm, hl⟩
  · exact .inr ⟨Q.rep hv, s, p', u', w', j, Q.transfer hs hv ht hn hsat, hl⟩

end Improve

end MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal
