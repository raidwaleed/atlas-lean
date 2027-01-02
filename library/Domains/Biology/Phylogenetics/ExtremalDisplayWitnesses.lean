/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.OctopusCharacterization
import Mathlib.Data.Fin.VecNotation

/-!
**Networks realizing the sharp display bound.** A sequence of directed ladder cores is joined
in series by bridges. Each two-rung piece consumes two new leaf labels, and a three-rung piece
consumes three. Splitting off one extra leaf at the root does not change the collection of
nontrivial cores. Trees and the exceptional one-reticulation case are treated separately.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem, sharpness)][atlasTreeChildDisplayCounts].
-/

namespace Domains.Biology.Phylogenetics.ExtremalDisplayWitnesses

open Domains.Biology.Phylogenetics.TreeOfBlobs
open Domains.Biology.Phylogenetics.TreeChildDisplayCounts
open Domains.Biology.Phylogenetics.OctopusCharacterization
open Domains.Biology.Phylogenetics.OctopusCores

/-- **Feasible leaf and reticulation counts.** For root outdegree two, the parameter range is
$n\ge2$, $0\le k<n$, and $k=1\Rightarrow n\ge3$. A single reticulation cannot give two distinct
leaf-labelled displays on two leaves without an underlying triangle.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem, sharpness)][atlasTreeChildDisplayCounts]. -/
@[expose] public def FeasibleCounts (n k : ℕ) : Prop := 2 ≤ n ∧ k < n ∧ (k = 1 → 3 ≤ n)

private abbrev Fiber {A B : Type*} (f : A → B) (z : B) := {a // f a = z}

private theorem fiber_sum {A B C : Type*} [Finite A] [Finite B] (f : A → C) (g : B → C) (z : C) :
    Nat.card (Fiber (Sum.elim f g) z) = Nat.card (Fiber f z) + Nat.card (Fiber g z) := by
  rw [← Nat.card_sum]
  apply Nat.card_congr
  exact
    { toFun := fun a => match a with
        | ⟨.inl i,h⟩ => .inl ⟨i,h⟩
        | ⟨.inr j,h⟩ => .inr ⟨j,h⟩
      invFun := Sum.elim (fun i => ⟨.inl i.val,i.property⟩) (fun j => ⟨.inr j.val,j.property⟩)
      left_inv := by rintro ⟨i | j,h⟩ <;> rfl
      right_inv := by rintro (i | j) <;> rfl }

private theorem fiber_comp {A B C : Type*} (f : A → B) (g : B → C) (inj : Function.Injective g)
    (v : B) : Nat.card (Fiber (g ∘ f) (g v)) = Nat.card (Fiber f v) :=
  Nat.card_congr (Equiv.subtypeEquivProp (funext fun _ => propext inj.eq_iff))

private theorem fiber_miss {A B : Type*} (f : A → B) (v : B) (miss : ∀ a, f a ≠ v) :
    Nat.card (Fiber f v) = 0 := by
  have empty : IsEmpty (Fiber f v) := ⟨fun a => miss a.val a.property⟩
  exact Nat.card_of_isEmpty

private structure Raw where
  X : Type
  V : Type
  E : Type
  fx : Fintype X
  fv : Fintype V
  fe : Fintype E
  root : V
  leaf : X → V
  src : E → V
  tgt : E → V

attribute [local instance] Raw.fx Raw.fv Raw.fe

private noncomputable abbrev inc (N : Raw) := fun v => Nat.card (Fiber N.tgt v)
private noncomputable abbrev out (N : Raw) := fun v => Nat.card (Fiber N.src v)
private abbrev Arc (N : Raw) (u v : N.V) := ∃ f, N.src f = u ∧ N.tgt f = v
private abbrev Link (N : Raw) (u v : N.V) := Arc N u v ∨ Arc N v u

open scoped Classical in
private noncomputable def stemIn (N : Raw) (v : N.V) : ℕ := inc N v + if v = N.root then 1 else 0

private abbrev TriFree (N : Raw) := ∀ a b c, Link N a b → Link N b c → ¬ Link N c a

private structure Sound (N : Raw) : Prop where
  rootIn : inc N N.root = 0
  labels : Function.Injective N.leaf
  leaf_iff : ∀ {v}, v ∈ Set.range N.leaf ↔ stemIn N v = 1 ∧ out N v = 0
  degrees : ∀ v, (stemIn N v = 1 ∧ out N v = 0) ∨ (stemIn N v = 1 ∧ out N v = 2) ∨
    (stemIn N v = 2 ∧ out N v = 1)
  simple : Function.Injective fun f => (N.src f, N.tgt f)
  rank : ∃ h : N.V → ℕ, ∀ f, h (N.src f) < h (N.tgt f)
  child : ∀ v, v ∉ Set.range N.leaf → ∃ w, Arc N v w ∧ inc N w = 1
  noTri : TriFree N

private structure Cap (l m a : ℕ) where
  src : Fin a → Fin m
  tgt : Fin a → Option (Fin m)
  leaf : Fin l → Fin m
  root : Fin m

private abbrev srcAt {l m a} (G : Cap l m a) (i j : Option (Fin m)) :=
  ∃ f, some (G.src f) = i ∧ G.tgt f = j

private abbrev capLink {l m a} (G : Cap l m a) (i j : Option (Fin m)) :=
  srcAt G i j ∨ srcAt G j i

private abbrev cin {l m a} (G : Cap l m a) (u : Fin m) := Fintype.card (Fiber G.tgt (some u))
private abbrev cout {l m a} (G : Cap l m a) (u : Fin m) := Fintype.card (Fiber G.src u)
private abbrev cstem {l m a} (G : Cap l m a) (u : Fin m) := cin G u + if u = G.root then 1 else 0

private structure Good {l m a} (G : Cap l m a) : Prop where
  input : cin G G.root = 0
  outlet : Fintype.card (Fiber G.tgt none) = 1
  rootOut : cout G G.root = 2
  labeling : Function.Injective G.leaf
  leaf_iff : ∀ {u}, (∃ x, G.leaf x = u) ↔ cstem G u = 1 ∧ cout G u = 0
  degrees : ∀ u, (cstem G u = 1 ∧ cout G u = 0) ∨ (cstem G u = 1 ∧ cout G u = 2) ∨
    (cstem G u = 2 ∧ cout G u = 1)
  simple : Function.Injective fun f => (G.src f, G.tgt f)
  order : ∀ f u, G.tgt f = some u → G.src f < u
  child : ∀ u, (¬ ∃ x, G.leaf x = u) → ∃ f, G.src f = u ∧ ∀ w, G.tgt f = some w → cin G w = 1
  noTri : ∀ i j k, capLink G i j → capLink G j k → ¬ capLink G k i

private def attachTarget (N : Raw) {m : ℕ} : Option (Fin m) → (Fin m ⊕ N.V)
  | none => .inr N.root
  | some u => .inl u

private theorem attachTarget_inj (N : Raw) (m : ℕ) :
    Function.Injective (attachTarget N (m := m)) := by
  rintro (a | a) (b | b) h <;> simp_all [attachTarget]

private abbrev graft {l m a} (G : Cap l m a) (N : Raw) : Raw where
  X := Fin l ⊕ N.X
  V := Fin m ⊕ N.V
  E := Fin a ⊕ N.E
  fx := inferInstance
  fv := inferInstance
  fe := inferInstance
  root := .inl G.root
  leaf := Sum.elim (.inl ∘ G.leaf) (.inr ∘ N.leaf)
  src := Sum.elim (.inl ∘ G.src) (.inr ∘ N.src)
  tgt := Sum.elim (attachTarget N ∘ G.tgt) (.inr ∘ N.tgt)

private theorem in_left {l m a} (G : Cap l m a) (N : Raw) (u : Fin m) :
    inc (graft G N) (.inl u) = cin G u := by
  change Nat.card (Fiber (Sum.elim _ _) _) = _
  rw [fiber_sum, fiber_miss (Sum.inr ∘ N.tgt) (.inl u) (fun _ h => by cases h), Nat.add_zero]
  exact (fiber_comp G.tgt (attachTarget N) (attachTarget_inj N m) (some u)).trans
    Nat.card_eq_fintype_card

private theorem out_left {l m a} (G : Cap l m a) (N : Raw) (u : Fin m) :
    out (graft G N) (.inl u) = cout G u := by
  change Nat.card (Fiber (Sum.elim _ _) _) = _
  rw [fiber_sum, fiber_miss (Sum.inr ∘ N.src) (.inl u) (fun _ h => by cases h), Nat.add_zero]
  exact (fiber_comp G.src _ Sum.inl_injective u).trans Nat.card_eq_fintype_card

private theorem out_right {l m a} (G : Cap l m a) (N : Raw) (u : N.V) :
    out (graft G N) (.inr u) = out N u := by
  change Nat.card (Fiber (Sum.elim _ _) _) = _
  rw [fiber_sum, fiber_miss (Sum.inl ∘ G.src) (.inr u) (fun _ h => by cases h), Nat.zero_add]
  exact fiber_comp N.src _ Sum.inr_injective u

private theorem in_right {l m a} {G : Cap l m a} (good : Good G) (N : Raw) (u : N.V) :
    inc (graft G N) (.inr u) = stemIn N u := by
  classical
  change Nat.card (Fiber (Sum.elim _ _) _) = _
  rw [fiber_sum, fiber_comp N.tgt _ Sum.inr_injective u]
  by_cases eq : u = N.root
  · subst u
    have h := (fiber_comp G.tgt (attachTarget N) (attachTarget_inj N m) none).trans
      (Nat.card_eq_fintype_card.trans good.outlet)
    change Nat.card (Fiber _ (Sum.inr N.root)) = 1 at h
    rw [h]; simp [stemIn, Nat.add_comm]
  · rw [fiber_miss (attachTarget N ∘ G.tgt) (.inr u) ?_]
    · simp [stemIn, eq]
    · intro f h
      cases ht : G.tgt f <;> simp_all [attachTarget]

private theorem stem_left {l m a} (G : Cap l m a) (N : Raw) (v : Fin m) :
    stemIn (graft G N) (.inl v) = cstem G v := by
  classical
  simp only [stemIn, in_left, cstem, graft, Sum.inl.injEq]

private theorem stem_right {l m a} {G : Cap l m a} (hG : Good G) (N : Raw) (v : N.V) :
    stemIn (graft G N) (.inr v) = stemIn N v := by
  classical
  simp only [stemIn, in_right hG, graft, reduceCtorEq, ↓reduceIte, Nat.add_zero]

private theorem lab_left {l m a} {G : Cap l m a} (N : Raw) {u : Fin m} :
    Sum.inl u ∈ Set.range (graft G N).leaf ↔ ∃ x, G.leaf x = u := by
  constructor
  · rintro ⟨x | x, h⟩
    · exact ⟨x, Sum.inl.inj h⟩
    · cases h
  · rintro ⟨x,h⟩
    exact ⟨Sum.inl x, congrArg Sum.inl h⟩

private theorem lab_right {l m a} (G : Cap l m a) {N : Raw} {v : N.V} :
    Sum.inr v ∈ Set.range (graft G N).leaf ↔ v ∈ Set.range N.leaf := by
  constructor
  · rintro ⟨x | x, h⟩
    · cases h
    · exact ⟨x, Sum.inr.inj h⟩
  · rintro ⟨x,h⟩
    exact ⟨Sum.inr x, congrArg Sum.inr h⟩

private theorem attach_left {N : Raw} {m} {o : Option (Fin m)} {w : Fin m}
    (h : attachTarget N o = .inl w) : o = some w := attachTarget_inj N m h

private theorem attach_right {N : Raw} {m} {o : Option (Fin m)} {w : N.V}
    (h : attachTarget N o = .inr w) : o = none ∧ w = N.root := by
  cases o <;> simp_all [attachTarget]

private theorem arc_ll {l m a} {G : Cap l m a} (N : Raw) {x y : Fin m} :
    Arc (graft G N) (.inl x) (.inl y) ↔ srcAt G (some x) (some y) := by
  constructor
  · rintro ⟨f | f, s, t⟩
    · exact ⟨f, congrArg some (Sum.inl.inj s), attach_left t⟩
    · cases s
  · rintro ⟨f,s,t⟩
    exact ⟨.inl f, congrArg Sum.inl (Option.some.inj s), congrArg (attachTarget N) t⟩

private theorem arc_rr {l m a} (G : Cap l m a) {N : Raw} {x y : N.V} :
    Arc (graft G N) (.inr x) (.inr y) ↔ Arc N x y := by
  constructor
  · rintro ⟨f | f, s, t⟩
    · cases s
    · exact ⟨f, Sum.inr.inj s, Sum.inr.inj t⟩
  · rintro ⟨f,s,t⟩
    exact ⟨.inr f, congrArg Sum.inr s, congrArg Sum.inr t⟩

private theorem arc_rl {l m a} (G : Cap l m a) (N : Raw) {x : Fin m} {y : N.V} :
    ¬ Arc (graft G N) (.inr y) (.inl x) := by
  rintro ⟨f | f, s, t⟩
  · cases s
  · cases t

private theorem arc_lr {l m a} (G : Cap l m a) (N : Raw) {x : Fin m} {y : N.V}
    (arc : Arc (graft G N) (.inl x) (.inr y)) : srcAt G (some x) none ∧ y = N.root := by
  rcases arc with ⟨f | f, s,t⟩
  · obtain ⟨v,r⟩ := attach_right t
    exact ⟨⟨f, congrArg some (Sum.inl.inj s), v⟩, r⟩
  · cases s

private theorem triangle_graft {l m a} {G : Cap l m a} {N : Raw} (hG : Good G) (hN : Sound N) :
    TriFree (graft G N) := by
  have ll {u v : Fin m} (h : Link (graft G N) (.inl u) (.inl v)) : capLink G (some u) (some v) :=
    h.imp (arc_ll (G := G) N).mp (arc_ll (G := G) N).mp
  have rr {u v : N.V} (h : Link (graft G N) (.inr u) (.inr v)) : Link N u v :=
    h.imp (arc_rr (N := N) G).mp (arc_rr (N := N) G).mp
  have lr {u : Fin m} {v : N.V} (h : Link (graft G N) (.inl u) (.inr v)) :=
    arc_lr G N (h.resolve_right (arc_rl G N))
  have twoL {u v : Fin m} {w : N.V} (h₁ : Link (graft G N) (.inl u) (.inl v))
      (h₂ : Link (graft G N) (.inl v) (.inr w)) (h₃ : Link (graft G N) (.inr w) (.inl u)) :=
    hG.noTri _ _ _ (ll h₁) (.inl (lr h₂).1) (.inr (lr h₃.symm).1)
  have twoR {u v : N.V} {w : Fin m} (h₁ : Link (graft G N) (.inr u) (.inr v))
      (h₂ : Link (graft G N) (.inr v) (.inl w)) (h₃ : Link (graft G N) (.inl w) (.inr u)) :
      False := by
    have eq := (lr h₃).2.trans (lr h₂.symm).2.symm
    have loop : Link N u u := by simpa only [← eq] using rr h₁
    exact hN.noTri _ _ _ loop loop loop
  rintro (u | u) (v | v) (w | w) h₁ h₂ h₃
  · exact hG.noTri _ _ _ (ll h₁) (ll h₂) (ll h₃)
  · exact twoL h₁ h₂ h₃
  · exact twoL h₃ h₁ h₂
  · exact twoR h₂ h₃ h₁
  · exact twoL h₂ h₃ h₁
  · exact twoR h₃ h₁ h₂
  · exact twoR h₁ h₂ h₃
  · exact hN.noTri _ _ _ (rr h₁) (rr h₂) (rr h₃)

private theorem sound_graft {l m a} {G : Cap l m a} {N : Raw} (hG : Good G) (hN : Sound N) :
    Sound (graft G N) := by
  classical
  refine ⟨(in_left G N G.root).trans hG.input, ?_, ?_, ?_, ?_, ?_, ?_, triangle_graft hG hN⟩
  · rintro (x | x) (y | y) eq
    · exact congrArg Sum.inl (hG.labeling (Sum.inl.inj eq))
    · cases eq
    · cases eq
    · exact congrArg Sum.inr (hN.labels (Sum.inr.inj eq))
  · rintro (v | v)
    · rw [lab_left, stem_left, out_left]; exact hG.leaf_iff
    · rw [lab_right, stem_right hG, out_right]; exact hN.leaf_iff
  · rintro (v | v)
    · rw [stem_left, out_left]; exact hG.degrees v
    · rw [stem_right hG, out_right]; exact hN.degrees v
  · rintro (f | f) (g | g) he
    · exact congrArg Sum.inl (hG.simple (Prod.ext (Sum.inl.inj (congrArg Prod.fst he))
        (attachTarget_inj N m (congrArg Prod.snd he))))
    · cases congrArg Prod.fst he
    · cases congrArg Prod.fst he
    · exact congrArg Sum.inr (hN.simple (Prod.ext (Sum.inr.inj (congrArg Prod.fst he))
        (Sum.inr.inj (congrArg Prod.snd he))))
  · obtain ⟨h, ord⟩ := hN.rank
    refine ⟨Sum.elim Fin.val (fun v => m + h v), ?_⟩
    rintro (f | f)
    · cases ht : G.tgt f with
      | none =>
        change (G.src f).val < Sum.elim _ _ (attachTarget N (G.tgt f))
        rw [ht]; exact (G.src f).isLt.trans_le (Nat.le_add_right ..)
      | some v =>
        change (G.src f).val < Sum.elim _ _ (attachTarget N (G.tgt f))
        rw [ht]; exact hG.order f v ht
    · exact Nat.add_lt_add_left (ord f) _
  · rintro (u | v) hleaf
    · obtain ⟨f, hs, keep⟩ := hG.child u (fun h => hleaf ((lab_left (G := G) N).mpr h))
      refine ⟨attachTarget N (G.tgt f), ⟨.inl f, congrArg Sum.inl hs, rfl⟩, ?_⟩
      cases ht : G.tgt f with
      | none =>
        change inc (graft G N) (.inr N.root) = 1
        rw [in_right hG, stemIn, hN.rootIn]; simp
      | some w => exact (in_left G N w).trans (keep w ht)
    · obtain ⟨w, ⟨f, hs, ht⟩, hd⟩ := hN.child v (fun h => hleaf ((lab_right (N := N) G).mpr h))
      have nr : w ≠ N.root := fun eq => by rw [eq,hN.rootIn] at hd; contradiction
      refine ⟨.inr w, ⟨.inr f, congrArg Sum.inr hs, congrArg Sum.inr ht⟩, ?_⟩
      rw [in_right hG, stemIn, hd]; simp [nr]

private abbrev bud : Raw where
  X := Unit
  V := Unit
  E := Empty
  fx := inferInstance
  fv := inferInstance
  fe := inferInstance
  root := ()
  leaf := id
  src := Empty.elim
  tgt := Empty.elim

private theorem bud_sound : Sound bud := by
  have di (v : bud.V) : inc bud v = 0 := Nat.card_of_isEmpty
  have do' (v : bud.V) : out bud v = 0 := Nat.card_of_isEmpty
  have ds (v : bud.V) : stemIn bud v = 1 := by
    rw [stemIn, di]; simp [Subsingleton.elim v bud.root]
  refine ⟨di _, Function.injective_id, fun {v} => ?_, fun v => .inl ⟨ds _, do' _⟩,
    fun f => Empty.elim f, ⟨fun _ => 0, fun f => Empty.elim f⟩, fun v h => (h ⟨v,rfl⟩).elim, ?_⟩
  · exact ⟨fun _ => ⟨ds v, do' v⟩, fun _ => ⟨v, rfl⟩⟩
  · rintro _ _ _ (⟨f,_⟩ | ⟨f,_⟩) <;> exact Empty.elim f

private abbrev fork : Cap 1 2 2 := ⟨![0,0], ![some 1,none], ![1], 0⟩
private abbrev single : Cap 2 6 7 := ⟨![0,1,2,0,2,1,3],
  ![some 1,some 2,none,some 3,some 3,some 4,some 5], ![4,5], 0⟩
private abbrev pair : Cap 2 8 10 := ⟨![0,1,2,3,3,1,0,2,4,5],
  ![some 1,some 2,some 3,none,some 4,some 4,some 5,some 5,some 6,some 7], ![6,7], 0⟩
private abbrev triple : Cap 3 12 15 := ⟨![0,1,2,3,4,5,5,3,4,1,2,0,6,7,8],
  ![some 1,some 2,some 3,some 4,some 5,none,some 6,some 6,some 7,some 7,some 8,some 8,
    some 9,some 10,some 11], ![9,10,11], 0⟩

private theorem good_fork : Good fork := by constructor <;> decide +kernel
private theorem good_single : Good single := by constructor <;> decide +kernel
private theorem good_pair : Good pair := by constructor <;> decide +kernel
private theorem good_triple : Good triple := by constructor <;> decide +kernel

private def close (N : Raw) (h : Sound N) (binary : out N N.root = 2) :
    RootedBinaryNetwork N.X N.V N.E where
  root := N.root
  leaf := N.leaf
  src := N.src
  tgt := N.tgt
  leaf_injective := h.labels
  indeg_root := h.rootIn
  outdeg_root := binary
  degree_cases v nr := by simpa only [stemIn, nr, ↓reduceIte, Nat.add_zero] using h.degrees v
  mem_range_leaf v := by
    rw [h.leaf_iff]
    by_cases nr : v = N.root
    · subst v; simp [binary]
    · simp [stemIn, nr]
  acyclic v path := by
    obtain ⟨level, increasing⟩ := h.rank
    have up {v w : N.V} (p : Relation.TransGen (Arc N) v w) : level v < level w := by
      induction p with
      | single edge => obtain ⟨f,rfl,rfl⟩ := edge; exact increasing f
      | tail _ edge ih => obtain ⟨f,rfl,rfl⟩ := edge; exact ih.trans (increasing f)
    exact (lt_irrefl _ (up path))

private theorem no_cycles_three (N : Raw) (h : Sound N) (binary : out N N.root = 2)
    (v : (close N h binary).toGraph.vertexSet)
    (walk : (close N h binary).toGraph.toSimpleGraph.Walk v v) :
    walk.IsCycle → walk.length ≠ 3 := by
  intro _ len
  have link {a b : (close N h binary).toGraph.vertexSet}
      (arc : (close N h binary).toGraph.toSimpleGraph.Adj a b) : Link N a.val b.val := by
    rcases arc.2 with ⟨f,⟨s,t⟩ | ⟨s,t⟩⟩
    · exact .inl ⟨f,s,t⟩
    · exact .inr ⟨f,s,t⟩
  match walk with
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil) => simp at len
  | .cons x (.cons y (.cons z .nil)) => exact h.noTri _ _ _ (link x) (link y) (link z)
  | .cons _ (.cons _ (.cons _ (.cons _ _))) =>
    simp only [SimpleGraph.Walk.length_cons] at len
    omega

private abbrev Ret (N : Raw) := {v // stemIn N v = 2}

private theorem ret_iff {N : Raw} (h : Sound N) {v : N.V} : stemIn N v = 2 ↔ inc N v = 2 := by
  by_cases nr : v = N.root
  · subst v; rw [stemIn, h.rootIn]; simp
  · simp [stemIn, nr]

private theorem ret_count (N : Raw) (h : Sound N) (binary : out N N.root = 2) :
    Nat.card (close N h binary).Reticulation = Nat.card (Ret N) :=
  Nat.card_congr (Equiv.subtypeEquivProp (funext fun v => propext (ret_iff h (v := v)).symm))

private theorem sum_subtype {A B : Type*} [Finite A] [Finite B] (P : A ⊕ B → Prop)
    (F : A → Prop) (G : B → Prop) (f : ∀ a, P (.inl a) ↔ F a) (g : ∀ b, P (.inr b) ↔ G b) :
    Nat.card {x // P x} = Nat.card {a // F a} + Nat.card {b // G b} := by
  rw [← Nat.card_sum]
  apply Nat.card_congr
  exact
    { toFun := fun x => match x with
        | ⟨.inl a,h⟩ => .inl ⟨a,(f a).mp h⟩
        | ⟨.inr b,h⟩ => .inr ⟨b,(g b).mp h⟩
      invFun := Sum.elim (fun x => ⟨.inl x.val,(f _).mpr x.property⟩)
        (fun y => ⟨.inr y.val,(g _).mpr y.property⟩)
      left_inv := by rintro ⟨a | b, h⟩ <;> rfl
      right_inv := by rintro (a | b) <;> rfl }

private abbrev capR {l m a} (G : Cap l m a) := Fintype.card {v // cstem G v = 2}

private theorem graft_count {l m a} {G : Cap l m a} (N : Raw) (g : Good G) :
    Nat.card (Ret (graft G N)) = capR G + Nat.card (Ret N) := by
  unfold capR
  rw [← Nat.card_eq_fintype_card]
  exact sum_subtype (fun v => stemIn (graft G N) v = 2) _ _
    (fun v => by rw [stem_left]) (fun v => by rw [stem_right g])

private structure Model (n k : ℕ) where
  raw : Raw
  ok : Sound raw
  taxa : Nat.card raw.X = n
  rets : Nat.card (Ret raw) = k
  binary : 2 ≤ n → out raw raw.root = 2

private def budModel : Model 1 0 where
  raw := bud
  ok := bud_sound
  taxa := Nat.card_unique
  rets := by
    have no : IsEmpty (Ret bud) := by
      refine ⟨fun ⟨v,h⟩ => ?_⟩
      simp [stemIn,Subsingleton.elim v bud.root] at h
    exact Nat.card_of_isEmpty
  binary := by omega

private def addCap {n k l m a} (M : Model n k) (G : Cap l m a) (g : Good G) (r : ℕ)
    (hr : capR G = r) : Model (n + l) (k + r) where
  raw := graft G M.raw
  ok := sound_graft g M.ok
  taxa := by
    change Nat.card (Fin l ⊕ M.raw.X) = _
    rw [Nat.card_sum, Nat.card_fin, M.taxa, Nat.add_comm]
  rets := by rw [graft_count M.raw g, M.rets, hr, Nat.add_comm]
  binary _ := (out_left G M.raw G.root).trans g.rootOut

private abbrev Slot (b : Bool) := Fin (if b then 6 else 4)
private abbrev Tip (b : Bool) := Fin (if b then 3 else 2)
private abbrev Tag (b : Bool) := Slot b ⊕ Tip b

private def upper : (b : Bool) → Tip b → Slot b
  | false => ![1,0]
  | true => ![3,1,0]

private def lower : (b : Bool) → Tip b → Slot b
  | false => ![3,2]
  | true => ![5,4,2]

private def coreArc (b : Bool) : Tag b → Tag b → Prop
  | .inl i, .inl j => j.val = i.val + 1
  | .inl i, .inr j => i = upper b j ∨ i = lower b j
  | .inr _, _ => False

private structure Diagram (V : Type) (R : V → V → Prop) (b : Bool) where
  embed : Tag b ↪ V
  induced : ∀ {i j}, R (embed i) (embed j) ↔ coreArc b i j

private abbrev points {V R b} (d : Diagram V R b) := Set.range d.embed

private structure Tiles (V : Type) (R : V → V → Prop) (hybrid : V → Prop) (t : ℕ) where
  I : Type
  fi : Fintype I
  kind : I → Bool
  core : (i : I) → Diagram V R (kind i)
  dis : ∀ i j, i ≠ j → Disjoint (points (core i)) (points (core j))
  covered : ∀ v, hybrid v → ∃ i, v ∈ points (core i)
  threes : Nat.card {i // kind i = true} = t

attribute [local instance] Tiles.fi

private abbrev RawTiles (N : Raw) (t : ℕ) := Tiles N.V (Arc N) (fun u => stemIn N u = 2) t
private abbrev CapTiles {l m a} (G : Cap l m a) (t : ℕ) := Tiles (Fin m)
  (fun u v => srcAt G (some u) (some v)) (fun u => cstem G u = 2) t

private def noneTiled {V : Type} {R : V → V → Prop} {P : V → Prop} (no : ∀ v, ¬ P v) :
    Tiles V R P 0 where
  I := Empty
  fi := inferInstance
  kind := Empty.elim
  core := fun i => Empty.elim i
  dis i := Empty.elim i
  covered v h := (no v h).elim
  threes := Nat.card_of_isEmpty

private def oneTiled {V : Type} {R : V → V → Prop} {P : V → Prop} (b : Bool) (D : Diagram V R b)
    (cover : ∀ v, P v → v ∈ points D) : Tiles V R P (if b then 1 else 0) where
  I := Unit
  fi := inferInstance
  kind _ := b
  core _ := D
  dis i j h := (h (Subsingleton.elim i j)).elim
  covered v h := ⟨(),cover v h⟩
  threes := by cases b <;> simp

private abbrev lifted {A B : Type} {R : A → A → Prop} {T : B → B → Prop} {b : Bool}
    (d : Diagram A R b) (f : A ↪ B) (arcs : ∀ x y, T (f x) (f y) ↔ R x y) : Diagram B T b :=
  ⟨d.embed.trans f, fun {i j} => (arcs _ _).trans (d.induced (i := i) (j := j))⟩

private def tile_graft {l m a k q} {G : Cap l m a} {N : Raw} (good : Good G) (L : CapTiles G k)
    (P : RawTiles N q) : RawTiles (graft G N) (k + q) where
  I := L.I ⊕ P.I
  fi := inferInstance
  kind := Sum.elim L.kind P.kind
  core
    | .inl i => lifted (L.core i) ⟨Sum.inl, Sum.inl_injective⟩ (fun _ _ => arc_ll (G := G) N)
    | .inr i => lifted (P.core i) ⟨Sum.inr, Sum.inr_injective⟩ (fun _ _ => arc_rr (N := N) G)
  dis := by
    rintro (i | i) (j | j) ne <;> apply Set.disjoint_left.mpr <;> rintro v ⟨x,hx⟩ ⟨y,hy⟩
    · have h := Sum.inl.inj (hx.trans hy.symm)
      exact Set.disjoint_left.mp (L.dis i j (fun eq => ne (congrArg Sum.inl eq)))
        ⟨x,rfl⟩ ⟨y,h.symm⟩
    · cases hx.trans hy.symm
    · cases hx.trans hy.symm
    · have h := Sum.inr.inj (hx.trans hy.symm)
      exact Set.disjoint_left.mp (P.dis i j (fun eq => ne (congrArg Sum.inr eq)))
        ⟨x,rfl⟩ ⟨y,h.symm⟩
  covered := by
    rintro (v | w) h
    · obtain ⟨i,x,eq⟩ := L.covered v ((stem_left G N v) ▸ h)
      exact ⟨.inl i,x,congrArg Sum.inl eq⟩
    · obtain ⟨i,x,eq⟩ := P.covered w ((stem_right good N w) ▸ h)
      exact ⟨.inr i,x,congrArg Sum.inr eq⟩
  threes := (sum_subtype (fun i => Sum.elim L.kind P.kind i = true) _ _
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)).trans (congrArg₂ Nat.add L.threes P.threes)

private abbrev duoMap : Tag false → Fin 8 := Sum.elim ![0,1,2,3] ![4,5]
private abbrev trioMap : Tag true → Fin 12 := Sum.elim ![0,1,2,3,4,5] ![6,7,8]

private def duo : Diagram (Fin 8) (fun u v => srcAt pair (some u) (some v)) false where
  embed := ⟨duoMap, by decide⟩
  induced := by rintro (i | i) (j | j) <;> revert i j <;> unfold srcAt coreArc <;> decide +kernel

private def trio : Diagram (Fin 12) (fun u v => srcAt triple (some u) (some v)) true where
  embed := ⟨trioMap, by decide⟩
  induced := by rintro (i | i) (j | j) <;> revert i j <;> unfold srcAt coreArc <;> decide +kernel

private def tilesPair : CapTiles pair 0 := oneTiled false duo (by
  change ∀ v, cstem pair v = 2 → ∃ j, duoMap j = v; decide +kernel)

private def tilesTriple : CapTiles triple 1 := oneTiled true trio (by
  change ∀ v, cstem triple v = 2 → ∃ j, trioMap j = v; decide +kernel)

private def tilesFork : CapTiles fork 0 := noneTiled (by decide)

private def tilesBud : RawTiles bud 0 := noneTiled (fun v h => by
  simp [stemIn,Subsingleton.elim v bud.root] at h)

private noncomputable def relabel {n k} (M : Model n k) : Fin n ≃ M.raw.X :=
  (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans M.taxa)).symm

private noncomputable def realize {n k} (M : Model n k) (hn : 2 ≤ n) :
    RootedBinaryNetwork (Fin n) M.raw.V M.raw.E :=
  { close M.raw M.ok (M.binary hn) with
    leaf := M.raw.leaf ∘ relabel M
    leaf_injective := M.ok.labels.comp (relabel M).injective
    mem_range_leaf := fun v => by
      rw [Set.range_comp, (relabel M).surjective.range_eq, Set.image_univ]
      exact (close M.raw M.ok (M.binary hn)).mem_range_leaf v }

private theorem realize_tc {n k} (M : Model n k) (hn : 2 ≤ n) : (realize M hn).IsTreeChild := by
  intro v no
  apply M.ok.child v
  intro h
  apply no
  change v ∈ Set.range (M.raw.leaf ∘ relabel M)
  rwa [Set.range_comp, (relabel M).surjective.range_eq, Set.image_univ]

private abbrev setOfTile {V R b} (d : Diagram V R b) {X E : Type} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) : Set N.toGraph.vertexSet := {v | v.val ∈ points d}

private theorem exact_core {X V E : Type} [Finite V] [Finite E] (N : RootedBinaryNetwork X V E)
    (b : Bool) (d : Diagram V N.toDigraph.Adj b) : IsLadderCore N (setOfTile d N) b := by
  have image : Set.range (fun i => (⟨d.embed i, trivial⟩ : N.toGraph.vertexSet)) =
      setOfTile d N := by
    ext v
    exact ⟨fun ⟨i, h⟩ => ⟨i, congrArg Subtype.val h⟩, fun ⟨i,h⟩ => ⟨i, Subtype.ext h⟩⟩
  cases b <;> refine ⟨d.embed, image, ?_⟩
  all_goals rintro (i | i) (j | j) <;> exact d.induced

private abbrev Packed (n k : ℕ) := (M : Model n k) × RawTiles M.raw (k % 2)

private theorem realized_octopus {n k} (M : Model n k) (T : RawTiles M.raw (k % 2)) (hn : 2 ≤ n) :
    IsOctopus (realize M hn) := by
  classical
  set N := realize M hn with hN
  have count : Nat.card N.Reticulation = k := (ret_count M.raw M.ok (M.binary hn)).trans M.rets
  set S := fun i => setOfTile (T.core i) N with hS
  have shape (i : T.I) : IsLadderCore N (S i) (T.kind i) := exact_core N _ (T.core i)
  have dis (i j : T.I) (h : i ≠ j) : Disjoint (S i) (S j) :=
    Set.disjoint_left.mpr fun _ a b => Set.disjoint_left.mp (T.dis i j h) a b
  have cover (r : N.Reticulation) : ∃ i, (⟨r.val,trivial⟩ : N.toGraph.vertexSet) ∈ S i :=
    T.covered r.val ((ret_iff M.ok).mpr r.property)
  obtain ⟨forward, back⟩ := blocks_of_core_cover N (realize_tc M hn) S T.kind shape dis cover
  have ct := T.threes
  unfold IsOctopus
  rw [count]
  split
  next even =>
    have zero := ct.trans even
    intro B
    obtain ⟨i, eq⟩ := forward B
    have keep : T.kind i = false := by
      cases hh : T.kind i
      · rfl
      · have nz := (Nat.card_pos_iff (α := {j // T.kind j = true})).mpr
          ⟨⟨⟨i,hh⟩⟩, inferInstance⟩
        omega
    exact eq ▸ keep ▸ shape i
  next odd =>
    have unit : Nat.card {i // T.kind i = true} = 1 := by omega
    obtain ⟨sub, ⟨⟨i, hi⟩⟩⟩ := Nat.card_eq_one_iff_unique.mp unit
    obtain ⟨B,hB⟩ := back i
    refine ⟨B, hB ▸ hi ▸ shape i, ?_⟩
    intro D different
    obtain ⟨j,hD⟩ := forward D
    have other : T.kind j = false := by
      cases hh : T.kind j with
      | false => rfl
      | true =>
        have ij := congrArg Subtype.val (sub.elim ⟨j,hh⟩ ⟨i,hi⟩)
        exact (different (Subtype.ext (hD.trans ((congrArg S ij).trans hB.symm)))).elim
    exact hD ▸ other ▸ shape j

private abbrev withLeaf {n k} (M : Model n k) : Model (n + 1) k :=
  addCap M fork good_fork 0 (by decide)

private def addLeaf {n k} (P : Packed n k) : Packed (n + 1) k :=
  ⟨withLeaf P.1, by
    change RawTiles (graft fork P.1.raw) (k % 2)
    simpa only [Nat.zero_add] using tile_graft good_fork tilesFork P.2⟩

private def addPair {n k} (P : Packed n k) : Packed (n + 2) (k + 2) :=
  ⟨addCap P.1 pair good_pair 2 (by decide), by
    change RawTiles (graft pair P.1.raw) ((k + 2) % 2)
    rw [show (k + 2) % 2 = 0 + k % 2 by omega]
    exact tile_graft good_pair tilesPair P.2⟩

private def seedThree : Packed 4 3 :=
  ⟨addCap budModel triple good_triple 3 (by decide), tile_graft good_triple tilesTriple tilesBud⟩

private def seedOne : Model 3 1 := addCap budModel single good_single 1 (by decide)

private def pairs {n k} (P : Packed n k) : (j : ℕ) → Packed (n + 2 * j) (k + 2 * j)
  | 0 => P
  | j + 1 => by simpa only [Nat.mul_succ, Nat.add_assoc] using addPair (pairs P j)

private def leaves {n k} (P : Packed n k) : (j : ℕ) → Packed (n + j) k
  | 0 => P
  | j + 1 => addLeaf (leaves P j)

private def leavesOne : (j : ℕ) → Model (3 + j) 1
  | 0 => seedOne
  | j + 1 => withLeaf (leavesOne j)

private noncomputable def packedModel (n k : ℕ) (lt : k < n) (hne : k ≠ 1) : Packed n k := by
  by_cases even : k % 2 = 0
  · have base := pairs (show Packed 1 0 from ⟨budModel, tilesBud⟩) (k / 2)
    have extend := leaves base (n - (k + 1))
    have labels : (1 + 2 * (k / 2)) + (n - (k + 1)) = n := by omega
    have count : 0 + 2 * (k / 2) = k := by omega
    exact cast (congrArg₂ Packed labels count) extend
  · have base := pairs seedThree ((k - 3) / 2)
    have extend := leaves base (n - (k + 1))
    have labels : 4 + 2 * ((k - 3) / 2) + (n - (k + 1)) = n := by omega
    have count : 3 + 2 * ((k - 3) / 2) = k := by omega
    exact cast (congrArg₂ Packed labels count) extend

private noncomputable def pick (n k : ℕ) (h : FeasibleCounts n k) : Model n k :=
  if one : k = 1 then by
    have hn : 3 + (n - 3) = n := by have hi := h.2.2 one; omega
    exact hn ▸ one ▸ leavesOne (n - 3)
  else (packedModel n k h.2.1 one).1

/-- **Attainment at every feasible pair of counts.** Given $n\ge2$ and $0\le k<n$, with
$n\ge3$ if $k=1$, there is a simple triangle-free binary tree-child network on exactly $n$
labels and with exactly $k$ reticulations whose number of distinct displays is $b(k)$. Here
$b(0)=1$, $b(1)=2$, $b(2j+2)=2^{j+1}$ and $b(2j+3)=3\cdot2^j$ for $j\ge0$. The witness is an
octopus precisely when $k\ne1$. For $k\ge2$ it is a series of two-rung cores with one three-rung
core if $k$ is odd; extra leaf splits do not add reticulations.

Source: construction derived here for [ATLAS, *Sharp lower bound on the number of trees displayed
by a tree-child network* (Theorem, sharpness)][atlasTreeChildDisplayCounts], crediting [C. Semple
and K. Wicke, *A sharp lower bound for the number of phylogenetic trees displayed by a tree-child
network* (Theorem 1.1) (not read; unverified)][sempleWicke2026display]. -/
public theorem sharp_bound_attained (n k : ℕ) (feasible : FeasibleCounts n k) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (N : RootedBinaryNetwork (Fin n) V E),
      Function.Injective (fun e => (N.src e, N.tgt e)) ∧ N.IsTreeChild ∧
      (∀ a, ∀ p : N.toGraph.toSimpleGraph.Walk a a, p.IsCycle → p.length ≠ 3) ∧
      Nat.card N.Reticulation = k ∧ (Set.range N.displayedClusters).ncard = displayBound k ∧
      (IsOctopus N ↔ k ≠ 1) := by
  classical
  set M := pick n k feasible with hm
  set N := realize M feasible.1 with hN
  have count : Nat.card N.Reticulation = k :=
    (ret_count M.raw M.ok (M.binary feasible.1)).trans M.rets
  have simple : Function.Injective fun e => (N.src e, N.tgt e) := M.ok.simple
  have child := realize_tc M feasible.1
  have nt (a : N.toGraph.vertexSet) (p : N.toGraph.toSimpleGraph.Walk a a) :=
    no_cycles_three M.raw M.ok (M.binary feasible.1) a p
  refine ⟨M.raw.V,M.raw.E,M.raw.fv,M.raw.fe,N,simple,child,nt,count,?_⟩
  by_cases one : k = 1
  · have cnt := displayCount_of_one N simple nt (count.trans one)
    exact ⟨cnt.trans (one ▸ rfl), ⟨fun h => (not_octopus_of_one N (count.trans one) h).elim,
      fun h => (h one).elim⟩⟩
  · have tile : Nonempty (RawTiles M.raw (k % 2)) := by
      simp only [hm, pick, one, ↓reduceDIte]
      exact ⟨(packedModel n k feasible.2.1 one).2⟩
    obtain ⟨T⟩ := tile
    have oct : IsOctopus N := realized_octopus M T feasible.1
    refine ⟨?_, ⟨fun _ => one, fun _ => oct⟩⟩
    by_cases zero : k = 0
    · exact (displayCount_of_zero N (count.trans zero)).trans (congrArg displayBound zero.symm)
    · have strong := (sharp_display_count N child simple nt).2.2.2 (by omega)
      exact (strong.mpr oct).trans (congrArg displayBound count)

private theorem count_bound {n : ℕ} {V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork (Fin n) V E) (tc : N.IsTreeChild) : Nat.card N.Reticulation < n := by
  classical
  set leaves := Set.range N.leaf with hl
  set rets : Set V := {v | Nat.card (Fiber N.tgt v) = 2} with hr
  set used := insert N.root rets with hu
  have root : N.root ∉ rets := by simp [hr, Fiber, N.indeg_root]
  have rt : rets.ncard = Nat.card N.Reticulation := (Nat.card_coe_set_eq rets).symm
  choose child arc deg using fun i : ↥(leavesᶜ) => tc i.val i.property
  have into (i : ↥(leavesᶜ)) : child i ∉ used := by
    intro h
    rcases Set.mem_insert_iff.mp h with eq | ret
    · have hd := deg i; rw [eq, N.indeg_root] at hd; contradiction
    · have hd := deg i; change Nat.card {f // N.tgt f = child i} = 2 at ret; omega
  have inj : Function.Injective (fun i : ↥(leavesᶜ) => (⟨child i,into i⟩ : ↥(usedᶜ))) := by
    intro i j eq
    have same : child i = child j := congrArg Subtype.val eq
    obtain ⟨a,asrc,atgt⟩ := arc i
    obtain ⟨b,bsrc,btgt⟩ := arc j
    obtain ⟨sub,_⟩ := Nat.card_eq_one_iff_unique.mp (deg j)
    have edges := sub.elim ⟨a,atgt.trans same⟩ ⟨b,btgt⟩
    exact Subtype.ext (asrc.symm.trans ((congrArg (fun e : Fiber N.tgt (child j) => N.src e.val)
      edges).trans bsrc))
  have le := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at le
  have a := Set.ncard_add_ncard_compl leaves
  have b := Set.ncard_add_ncard_compl used
  have ns : leaves.ncard = n :=
    (Set.ncard_range_of_injective N.leaf_injective).trans (Nat.card_fin n)
  have ks : used.ncard = rets.ncard + 1 := Set.ncard_insert_of_notMem root
  omega

private theorem nontrivial_tree {n : ℕ} {V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork (Fin n) V E) (tc : N.IsTreeChild)
    (simple : Function.Injective fun e => (N.src e, N.tgt e)) (zero : Nat.card N.Reticulation = 0) :
    2 ≤ n := by
  have none : IsEmpty N.Reticulation := (Nat.card_eq_zero.mp zero).resolve_right
    (fun hi => not_finite_iff_infinite.mpr hi inferInstance)
  obtain ⟨s⟩ := (Nat.card_pos_iff.mp (N.card_switching ▸ Nat.two_pow_pos _)).1
  obtain ⟨f,g,ne,_⟩ := Nat.card_eq_two_iff.mp N.outdeg_root
  have ne' : N.tgt f.val ≠ N.tgt g.val := fun eq => ne (Subtype.ext
    (simple (Prod.ext (f.property.trans g.property.symm) eq)))
  have sel (f : Fiber N.src N.root) : (N.switchedDigraph s).Adj N.root (N.tgt f.val) :=
    ⟨_,f.property,rfl,fun hd => (none.false ⟨_, hd⟩).elim⟩
  obtain ⟨x,hx⟩ := tc.exists_persistent_leaf (N.tgt f.val)
  obtain ⟨y,hy⟩ := tc.exists_persistent_leaf (N.tgt g.val)
  have sep {u v : V} (uv : u ≠ v) (ru : N.toDigraph.Adj N.root u)
      (rv : (N.switchedDigraph s).Adj N.root v) :
      ¬ Relation.ReflTransGen (N.switchedDigraph s).Adj u v := by
    intro h
    rcases h.cases_tail with eq | ⟨w,uw,wv⟩
    · exact uv eq.symm
    · have wr := N.switched_parent_unique wv rv
      exact N.acyclic N.root ((Relation.TransGen.single ru).trans_left (wr ▸
        uw.mono (fun _ _ a => N.switchedAdj_le s a) _ _))
  have xy : x ≠ y := by
    rintro rfl
    exact (N.switchedAncestors_comparable s (hx s) (hy s)).elim
      (sep ne' (N.switchedAdj_le s (sel f)) (sel g))
      (sep ne'.symm (N.switchedAdj_le s (sel g)) (sel f))
  have non : Nontrivial (Fin n) := ⟨⟨x,y,xy⟩⟩
  have hn := Finite.one_lt_card_iff_nontrivial.mpr non
  rw [Nat.card_fin] at hn
  omega

private theorem two_leaf_limit {n : ℕ} {V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork (Fin n) V E) (n2 : n ≤ 2) :
    (Set.range N.displayedClusters).ncard ≤ 1 := by
  classical
  have every (s : N.Switching) (A : Set (Fin n)) (h : A.Nonempty) : A ∈ N.displayedClusters s := by
    rcases h.exists_eq_singleton_or_nontrivial with ⟨x,rfl⟩ | hs
    · exact ⟨h,N.leaf x,N.switchedCluster_leaf s x⟩
    · have lower := (Set.one_lt_ncard_iff_nontrivial).mpr hs
      have bound : (Set.univ : Set (Fin n)).ncard = n := by simp
      have full : A = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by omega)
      exact ⟨h,N.root,(N.switchedCluster_root s).trans full.symm⟩
  have sub : Set.range N.displayedClusters ⊆ {{A : Set (Fin n) | A.Nonempty}} := by
    rintro _ ⟨s,rfl⟩
    exact Set.ext (fun A => ⟨fun d => d.1, every s A⟩)
  simpa only [Set.ncard_singleton] using Set.ncard_le_ncard sub

/-- **Necessary parameter conditions.** A finite simple binary tree-child network on $n$ labels
with no underlying triangles and $k$ reticulations satisfies $2\le n$, $k<n$, and $k=1$ implies
$n\ge3$. Indeed, the tree-child property injects the non-leaves into the children of indegree
one. On two labels there is only one binary tree, so the one-reticulation display count of two
cannot occur there.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem, parameter range)][atlasTreeChildDisplayCounts]. -/
public theorem feasibleCounts_of_network {n : ℕ} {V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork (Fin n) V E) (simple : Function.Injective fun e => (N.src e, N.tgt e))
    (tc : N.IsTreeChild) (nt : ∀ a, ∀ p : N.toGraph.toSimpleGraph.Walk a a,
      p.IsCycle → p.length ≠ 3) : FeasibleCounts n (Nat.card N.Reticulation) := by
  have bound := count_bound N tc
  refine ⟨?_, bound, ?_⟩
  · by_cases zero : Nat.card N.Reticulation = 0
    · exact nontrivial_tree N tc simple zero
    · omega
  · intro one
    by_contra! small
    have upper := two_leaf_limit N (by omega)
    rw [displayCount_of_one N simple nt one] at upper
    contradiction

end Domains.Biology.Phylogenetics.ExtremalDisplayWitnesses
