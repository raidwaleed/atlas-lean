/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import MathlibExt.Combinatorics.SimpleGraph.ClawFreeDomination
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Small obstructions for restricted coloring

A graph with no short induced cycle or claw has at most two neighbors per vertex.
If no four vertices split into two noninteracting pairs, even a five-vertex path is
impossible. Only induced subgraphs of the two exceptional graphs remain.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs

open SimpleGraph

/-- Among four distinct vertices, every partition into pairs has a crossing edge. -/
@[expose] public def Crossing {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c d, [a, b, c, d].Nodup → G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d

/-- The crossing property passes to induced subgraphs. -/
public theorem Crossing.of_induced {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (hg : Crossing G) (he : H.IsIndContained G) : Crossing H := by
  obtain ⟨f⟩ := he
  intro a b c d h
  simpa only [f.map_adj_iff] using hg (f a) (f b) (f c) (f d) (h.map f.injective)

variable {V : Type} {G : SimpleGraph V} {a b c d e : V}

private theorem triangle (ab : G.Adj a b) (bc : G.Adj b c) (ac : G.Adj a c) :
    (⊤ : SimpleGraph (Fin 3)).IsIndContained G := by
  let f := ![a, b, c]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, ab.ne, bc.ne, ac.ne, ab.ne.symm, bc.ne.symm, ac.ne.symm]
  · intro i j
    change G.Adj (f i) (f j) ↔ _
    fin_cases i <;> fin_cases j <;> simp [f, ab, bc, ac, ab.symm, bc.symm, ac.symm]

private theorem square (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (ad : G.Adj a d)
    (ac : ¬ G.Adj a c) (bd : ¬ G.Adj b d) (nac : a ≠ c) (nbd : b ≠ d) :
    (cycleGraph 4).IsIndContained G := by
  let f := ![a, b, c, d]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [f, ab.ne, bc.ne, cd.ne, ad.ne, nac, nbd,
      ab.ne.symm, bc.ne.symm, cd.ne.symm, ad.ne.symm, nac.symm, nbd.symm]
  · intro i j
    change G.Adj (f i) (f j) ↔ _
    have ca := mt (Adj.symm (G := G) (u := c) (v := a)) ac
    have db := mt (Adj.symm (G := G) (u := d) (v := b)) bd
    fin_cases i <;> fin_cases j <;>
      simp [f, ab, bc, cd, ad, ac, bd, ab.symm, bc.symm, cd.symm, ad.symm, ca, db,
        cycleGraph_adj, show -(2 : Fin 4) ≠ 1 by decide, show -(3 : Fin 4) = 1 by decide]

private theorem pentagon (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (de : G.Adj d e) (ae : G.Adj a e) (ht : ¬ (⊤ : SimpleGraph (Fin 3)).IsIndContained G) :
    (cycleGraph 5).IsIndContained G := by
  have no {u v w} (hu : G.Adj u v) (hv : G.Adj v w) : ¬ G.Adj u w :=
    fun h => ht (triangle hu hv h)
  have ac := no ab bc
  have bd := no bc cd
  have ce := no cd de
  have ad := no ae de.symm
  have be := no ab.symm ae
  have ca := no bc.symm ab.symm
  have db := no cd.symm bc.symm
  have ec := no de.symm cd.symm
  have da := no de ae.symm
  have eb := no ae.symm ab
  have nac : a ≠ c := fun h => ad (h.symm ▸ cd)
  have nbd : b ≠ d := fun h => be (h.symm ▸ de)
  have nce : c ≠ e := fun h => ca (h.symm ▸ ae.symm)
  have nad : a ≠ d := fun h => ac (h.symm ▸ cd.symm)
  have nbe : b ≠ e := fun h => bd (h.symm ▸ de.symm)
  let f := ![a, b, c, d, e]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [f, ab.ne, bc.ne, cd.ne, de.ne, ae.ne, nac, nbd,
      nce, nad, nbe, ab.ne.symm, bc.ne.symm, cd.ne.symm, de.ne.symm, ae.ne.symm,
      nac.symm, nbd.symm, nce.symm, nad.symm, nbe.symm]
  · intro i j
    change G.Adj (f i) (f j) ↔ _
    fin_cases i <;> fin_cases j <;>
      simp [f, ab, bc, cd, de, ae, ab.symm, bc.symm, cd.symm, de.symm, ae.symm,
        ac, bd, ce, ad, be, ca, db, ec, da, eb, cycleGraph_adj, show -(2 : Fin 5) ≠ 1 by decide,
        show -(3 : Fin 5) ≠ 1 by decide, show -(4 : Fin 5) = 1 by decide]

private theorem pathFour (hc : Crossing G) (hs : G.IsClawFree)
    (ht : ¬ (⊤ : SimpleGraph (Fin 3)).IsIndContained G)
    (hq : ¬ (cycleGraph 4).IsIndContained G) (hp : ¬ (cycleGraph 5).IsIndContained G)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (nac : a ≠ c) (nbd : b ≠ d) :
    G.IsIndContained (pathGraph 4) := by
  classical
  have nt {u v w} (hu : G.Adj u v) (hv : G.Adj v w) : ¬ G.Adj u w :=
    fun h => ht (triangle hu hv h)
  have ac := nt ab bc
  have bd := nt bc cd
  have ad : ¬ G.Adj a d := fun h => hq (square ab bc cd h ac bd nac nbd)
  have nad : a ≠ d := fun h => ac (h.symm ▸ cd.symm)
  have all (x : V) : x = a ∨ x = b ∨ x = c ∨ x = d := by
    by_contra! hx
    have bx : ¬ G.Adj b x := fun h => hs ⟨b, a, c, x, ab.ne.symm, bc.ne, h.ne,
      nac, hx.1.symm, hx.2.2.1.symm, ab.symm, bc, h, ac, nt ab h, nt bc.symm h⟩
    have cx : ¬ G.Adj c x := fun h => hs ⟨c, b, d, x, bc.ne.symm, cd.ne, h.ne,
      nbd, hx.2.1.symm, hx.2.2.2.symm, bc.symm, cd, h, bd, nt bc h, nt cd.symm h⟩
    have ax : G.Adj a x := by
      have h := hc a b d x (by simp [ab.ne, nad, nbd, hx.1.symm, hx.2.1.symm, hx.2.2.2.symm])
      tauto
    have dx : G.Adj d x := by
      have h := hc d c a x (by simp [cd.ne.symm, nad.symm, nac.symm, hx.1.symm,
        hx.2.2.1.symm, hx.2.2.2.symm])
      have da : ¬ G.Adj d a := fun h => ad h.symm
      have ca : ¬ G.Adj c a := fun h => ac h.symm
      tauto
    exact hp (pentagon ab bc cd dx ax ht)
  let f (x : V) : Fin 4 := if x = a then 0 else if x = b then 1 else if x = c then 2 else 3
  have fa : f a = 0 := by simp [f]
  have fb : f b = 1 := by simp [f, ab.ne.symm]
  have fc : f c = 2 := by simp [f, nac.symm, bc.ne.symm]
  have fd : f d = 3 := by simp [f, nad.symm, nbd.symm, cd.ne.symm]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro x y
    rcases all x with rfl | rfl | rfl | rfl <;> rcases all y with rfl | rfl | rfl | rfl <;>
      simp [fa, fb, fc, fd]
  · intro x y
    change (pathGraph 4).Adj (f x) (f y) ↔ _
    have da : ¬ G.Adj d a := fun h => ad h.symm
    have ca : ¬ G.Adj c a := fun h => ac h.symm
    have db : ¬ G.Adj d b := fun h => bd h.symm
    rcases all x with rfl | rfl | rfl | rfl <;> rcases all y with rfl | rfl | rfl | rfl <;>
      simp [fa, fb, fc, fd, ab, bc, cd, ab.symm, bc.symm, cd.symm, ac, ad, bd, da, ca, db,
        pathGraph_adj]

/-- A finite graph with the crossing property, no induced claw and no induced cycle of
length three, four or five embeds inducedly in `P₄` or `P₁ + P₃`. -/
public theorem exceptional {h : ℕ} (H : SimpleGraph (Fin h)) (hc : Crossing H)
    (hs : H.IsClawFree) (ht : ¬ (⊤ : SimpleGraph (Fin 3)).IsIndContained H)
    (hq : ¬ (cycleGraph 4).IsIndContained H) (hp : ¬ (cycleGraph 5).IsIndContained H) :
    H.IsIndContained (pathGraph 4) ∨ H.IsIndContained (pathGraph 1 ⊕g pathGraph 3) := by
  classical
  by_cases he : ∃ a b, H.Adj a b
  case neg =>
    right
    push Not at he
    have hh : h ≤ 3 := by
      by_contra! gt
      have h' := hc ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
        (by simp [Fin.ext_iff])
      simp [he] at h'
    let f : Fin 3 → Fin 1 ⊕ Fin 3 := ![.inl 0, .inr 0, .inr 2]
    have fi : Function.Injective f := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [f]
    have hn (i j : Fin 3) : ¬ (pathGraph 1 ⊕g pathGraph 3).Adj (f i) (f j) := by
      fin_cases i <;> fin_cases j <;> simp [f, pathGraph_adj]
    refine ⟨⟨⟨fun x => f (Fin.castLE hh x), fun x y eq => Fin.ext (congrArg (@Fin.val 3) (fi eq))⟩,
      fun {x y} => iff_of_false (hn (Fin.castLE hh x) (Fin.castLE hh y)) (he x y)⟩⟩
  by_cases h3 : ∃ a b c, H.Adj a b ∧ H.Adj b c ∧ a ≠ c
  case neg =>
    right
    obtain ⟨a, b, ab⟩ := he
    have ha (x) (hx : x ≠ b) : ¬ H.Adj a x := fun h => h3 ⟨b, a, x, ab.symm, h, hx.symm⟩
    have hb (x) (hx : x ≠ a) : ¬ H.Adj b x := fun h => h3 ⟨a, b, x, ab, h, hx.symm⟩
    have un (x y) (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) : x = y := by
      by_contra xy
      have := hc a b x y (by simp [ab.ne, xa.symm, xb.symm, ya.symm, yb.symm, xy])
      simp [ha x xb, ha y yb, hb x xa, hb y ya] at this
    let f (x : Fin h) : Fin 1 ⊕ Fin 3 :=
      if x = a then .inr 0 else if x = b then .inr 1 else .inl 0
    refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
    · intro x y
      simp only [f]
      specialize un x y; split_ifs <;> grind
    · intro x y
      change (pathGraph 1 ⊕g pathGraph 3).Adj (f x) (f y) ↔ H.Adj x y
      have ba := ab.symm
      have sym : ∀ i j, H.Adj i j → H.Adj j i := fun _ _ h => h.symm
      have ir : ∀ i, ¬ H.Adj i i := fun _ h => h.ne rfl
      simp only [f]
      specialize un x y; split_ifs <;> simp [pathGraph_adj] <;> grind
  obtain ⟨a, b, c, ab, bc, nac⟩ := h3
  by_cases h4 : ∃ u v w x, H.Adj u v ∧ H.Adj v w ∧ H.Adj w x ∧ u ≠ w ∧ v ≠ x
  · obtain ⟨u, v, w, x, uv, vw, wx, uw, vx⟩ := h4
    exact .inl (pathFour hc hs ht hq hp uv vw wx uw vx)
  right
  have ac : ¬ H.Adj a c := fun h => ht (triangle ab bc h)
  have ca : ¬ H.Adj c a := fun h => ac h.symm
  have ha (x) (hx : x ≠ b) : ¬ H.Adj a x := fun h =>
    h4 ⟨x, a, b, c, h.symm, ab, bc, hx, nac⟩
  have hd (x) (hx : x ≠ b) : ¬ H.Adj c x := fun h =>
    h4 ⟨a, b, c, x, ab, bc, h, nac, hx.symm⟩
  have hb (x) (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) : ¬ H.Adj b x := fun h =>
    hs ⟨b, a, c, x, ab.ne.symm, bc.ne, h.ne, nac, xa.symm, xc.symm, ab.symm, bc, h, ac,
      ha x xb, hd x xb⟩
  have un (x y) (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c)
      (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c) : x = y := by
    by_contra xy
    have := hc a c x y (by simp [nac, xa.symm, xc.symm, ya.symm, yc.symm, xy])
    simp [ha x xb, ha y yb, hd x xb, hd y yb] at this
  let f (x : Fin h) : Fin 1 ⊕ Fin 3 :=
    if x = a then .inr 0 else if x = b then .inr 1 else if x = c then .inr 2 else .inl 0
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro x y
    simp only [f]
    specialize un x y; split_ifs <;> grind
  · intro x y
    change (pathGraph 1 ⊕g pathGraph 3).Adj (f x) (f y) ↔ H.Adj x y
    have ba := ab.symm
    have cb := bc.symm
    have sym : ∀ i j, H.Adj i j → H.Adj j i := fun _ _ h => h.symm
    have ir : ∀ i, ¬ H.Adj i i := fun _ h => h.ne rfl
    simp only [f]
    specialize un x y; split_ifs <;> simp [pathGraph_adj] <;> grind

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs
