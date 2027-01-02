/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs.Carrier
public import CSLibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs.Negator
public import CSLibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs.Patterns
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Mathlib.Tactic.FinCases

/-!
# A claw-free three-coloring reduction

Use one chain per vertex-color pair. Each occurrence gets a window of four negators.
The unused last signal separates the constraints of successive windows. Giving each
vertex at most two incidences with generating cliques rules out induced claws.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs

open GraphColoring (Graph GraphColoringFeasible GraphColoringInstance)
open Cslib.Complexity PolynomialEncoding
open MetaMathlibExt Pole

private abbrev C := Fin 3
private abbrev Var := ℕ × ℕ
private abbrev Cell := Var × ℕ
private abbrev Site := Cell × ℕ
private abbrev Face := List Site
private abbrev Wire := Site × Site × Bool

/-! ## Turning cliques into an edge list -/

private def share (ts : List Face) (x y : Site) : Bool :=
  ts.any fun t => (t.any fun a => decide (x = a)) && (t.any fun a => decide (y = a))

private theorem share_iff {ts : List Face} {x y : Site} :
    share ts x y = true ↔ ∃ t ∈ ts, x ∈ t ∧ y ∈ t := by
  simp only [share, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  simp

private theorem share_symm (ts : List Face) (x y : Site) : share ts x y = share ts y x := by
  rw [Bool.eq_iff_iff, share_iff, share_iff]
  exact exists_congr fun _ => and_congr_right fun _ => and_comm

private def Proper (f : Site → C) (t : Face) : Prop :=
  ∀ x ∈ t, ∀ y ∈ t, x ≠ y → f x ≠ f y

private theorem proper_iff {vs : List Site} {ts : List Face} (hn : vs.Nodup)
    (hb : ∀ t ∈ ts, ∀ x ∈ t, x ∈ vs) :
    GraphColoringFeasible (emit vs (share ts) 3) ↔ ∃ f, ∀ t ∈ ts, Proper f t := by
  change (Graph (emit vs (share ts) 3)).Colorable 3 ↔ _
  have adj := emit_adj vs (share ts) 3 (share_symm ts)
  constructor
  · rintro ⟨g⟩
    let pos (x) (hx : x ∈ vs) : Fin vs.length := ⟨vs.idxOf x, List.idxOf_lt_length_iff.mpr hx⟩
    have atPos (x) (hx : x ∈ vs) : vs.get (pos x hx) = x := List.idxOf_get _
    refine ⟨fun x => if hx : x ∈ vs then g (pos x hx) else 0, ?_⟩
    intro t ht x hx y hy hne
    have a := hb _ ht _ hx
    have b := hb _ ht _ hy
    simp only [a, b, ↓reduceDIte]
    apply g.valid
    apply (adj _ _).mpr
    constructor
    · intro he
      exact hne ((atPos x a).symm.trans ((congrArg vs.get he).trans (atPos y b)))
    · rw [atPos x a, atPos y b]
      exact share_iff.mpr ⟨_, ht, hx, hy⟩
  · rintro ⟨f, hf⟩
    refine ⟨SimpleGraph.Coloring.mk (fun i => f (vs.get i)) ?_⟩
    intro i j h
    obtain ⟨hne, h⟩ := (adj i j).mp h
    obtain ⟨t, ht, hi, hj⟩ := share_iff.mp h
    exact hf _ ht _ hi _ hj (mt hn.get_inj_iff.mp hne)

private def AtMostTwo (ts : List Face) : Prop :=
  ∀ x a b c, a ∈ ts → b ∈ ts → c ∈ ts → x ∈ a → x ∈ b → x ∈ c →
    a = b ∨ a = c ∨ b = c

private theorem no_claw (vs : List Site) (ts : List Face) (ht : AtMostTwo ts) :
    (Graph (emit vs (share ts) 3)).IsClawFree := by
  rintro ⟨x, a, b, c, _, _, _, ab, ac, bc, ha, hb, hc, nab, nac, nbc⟩
  have adj := emit_adj vs (share ts) 3 (share_symm ts)
  obtain ⟨u, hu, ux, ua⟩ := share_iff.mp ((adj x a).mp ha).2
  obtain ⟨v, hv, vx, vb⟩ := share_iff.mp ((adj x b).mp hb).2
  obtain ⟨w, hw, wx, wc⟩ := share_iff.mp ((adj x c).mp hc).2
  rcases ht _ _ _ _ hu hv hw ux vx wx with rfl | rfl | rfl
  · exact nab ((adj _ _).mpr ⟨ab, share_iff.mpr ⟨_, hu, ua, vb⟩⟩)
  · exact nac ((adj _ _).mpr ⟨ac, share_iff.mpr ⟨_, hu, ua, wc⟩⟩)
  · exact nbc ((adj _ _).mpr ⟨bc, share_iff.mpr ⟨_, hv, vb, wc⟩⟩)

private theorem poly_share {ts : Input → List Face} (ht : PolyRaw ts) :
    PolyRaw fun p : Input × Site × Site => share (ts p.1) p.2.1 p.2.2 := by
  let T := Input × Site × Site
  have mem {f : T → Site} (hf : PolyRaw f) :
      PolyRaw fun q : T × Face => q.2.any fun x => decide (f q.1 = x) :=
    PolyRaw.any_comp (p := fun (q : T × Face) x => decide (f q.1 = x)) PolyRaw.snd
      (PolyRaw.decide_eq ((PolyRaw.fst.comp PolyRaw.fst).comp hf) PolyRaw.snd)
  exact PolyRaw.any_comp (p := fun (q : T) (t : Face) => (t.any fun x => decide (q.2.1 = x)) &&
      (t.any fun x => decide (q.2.2 = x))) (PolyRaw.fst.comp ht)
    (PolyRaw.boolOp Bool.and (mem (PolyRaw.snd.comp PolyRaw.fst))
      (mem (PolyRaw.snd.comp PolyRaw.snd)))

/-! ## Cells and wires -/

-- Positions 0,1 and 2,3 are the left and right pairs, and 4 carries the signal.
-- Positions 5 through 12 are the eight internal edges, in the order used by `Pole.extend`.
private def table : List (List ℕ) :=
  [[5, 6, 7], [8, 9, 10], [5, 11, 2], [11, 8, 0], [6, 12, 1], [12, 9, 3], [7, 10, 4]]

private def block (u : Cell) : List Face := table.map fun t => t.map (u, ·)

private def aux (x : Site) (i : ℕ) : Site := (x.1, x.2 + 13 + 5 * i)

private def bridge (w : Wire) : List Face :=
  if w.2.2 then [[w.1, aux w.1 0, aux w.1 1], [w.2.1, aux w.1 0, aux w.1 1]]
  else [[w.1, w.2.1]]

private def Uses (w : Wire) (x : Site) : Prop := x = w.1 ∨ x = w.2.1

private def Matching (us : List Cell) (ws : List Wire) : Prop :=
  (∀ w ∈ ws, w.1 ≠ w.2.1 ∧ ∀ x, Uses w x → x.1 ∈ us ∧ x.2 < 5) ∧
    ∀ w ∈ ws, ∀ v ∈ ws, ∀ x, Uses w x → Uses v x → w = v

private def faces (us : List Cell) (ws : List Wire) : List Face :=
  us.flatMap block ++ ws.flatMap bridge

private def vertices (us : List Cell) := us ×ˢ List.range 23

private theorem block_info {u : Cell} {t : Face} {x : Site} (h : t ∈ block u) (hx : x ∈ t) :
    x.1 = u ∧ x.2 < 13 ∧ ∃ l ∈ table, x.2 ∈ l ∧ t = l.map (u, ·) := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  refine ⟨rfl, ?_, l, hl, hj, rfl⟩
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hj <;> dsimp <;> omega

private theorem bridge_info {w : Wire} {t : Face} {x : Site} (h : t ∈ bridge w) (hx : x ∈ t) :
    Uses w x ∨ x = aux w.1 0 ∨ x = aux w.1 1 := by
  unfold bridge at h
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [Uses] at hx ⊢ <;> tauto
  · simp at h
    subst t
    simp [Uses] at hx ⊢
    tauto

private theorem face_bound {us : List Cell} {ws : List Wire} (hm : Matching us ws) :
    ∀ t ∈ faces us ws, ∀ x ∈ t, x ∈ vertices us := by
  intro t ht x hx
  have h : x.1 ∈ us ∧ x.2 < 23 := by
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨u, hu, hb⟩ := List.mem_flatMap.mp h
      obtain ⟨eq, lt, _⟩ := block_info hb hx
      exact ⟨eq.symm ▸ hu, by omega⟩
    · obtain ⟨w, hw, hb⟩ := List.mem_flatMap.mp h
      have b := (hm.1 _ hw).2
      have a := b w.1 (.inl rfl)
      rcases bridge_info hb hx with hu | rfl | rfl
      · exact ⟨(b x hu).1, (b x hu).2.trans (by decide)⟩
      · exact ⟨a.1, by simp [aux]; omega⟩
      · exact ⟨a.1, by simp [aux]; omega⟩
  exact List.mem_product.mpr ⟨h.1, List.mem_range.mpr h.2⟩

private theorem table_counts : ∀ i : Fin 13, ∀ a ∈ table, ∀ b ∈ table,
    i.val ∈ a → i.val ∈ b → (i.val < 5 → a = b) ∧
      ∀ c ∈ table, i.val ∈ c → a = b ∨ a = c ∨ b = c := by
  decide +kernel

private theorem base_faces {us : List Cell} {x : Site} {t : Face}
    (h : t ∈ us.flatMap block) (hx : x ∈ t) :
    x.2 < 13 ∧ ∃ l ∈ table, x.2 ∈ l ∧ t = l.map (x.1, ·) := by
  obtain ⟨_, _, hb⟩ := List.mem_flatMap.mp h
  obtain ⟨rfl, h⟩ := block_info hb hx
  exact h

private theorem external_faces {us : List Cell} {ws : List Wire} (hm : Matching us ws)
    {w : Wire} (hw : w ∈ ws) {t : Face} (ht : t ∈ bridge w) {x : Site} (hx : x ∈ t) :
    (x.2 < 5 ∧ Uses w x) ∨ (13 ≤ x.2 ∧ w.1 = (x.1, (x.2 - 13) % 5)) := by
  have lt := ((hm.1 _ hw).2 w.1 (.inl rfl)).2
  rcases bridge_info ht hx with h | rfl | rfl
  · exact .inl ⟨((hm.1 _ hw).2 x h).2, h⟩
  · exact .inr ⟨by simp [aux], Prod.ext rfl (by simp [aux]; omega)⟩
  · exact .inr ⟨by simp [aux], Prod.ext rfl (by simp [aux]; omega)⟩

private theorem external_unique {us : List Cell} {ws : List Wire} (hm : Matching us ws)
    {x : Site} {w v : Wire} {a b : Face} (hw : w ∈ ws) (ha : a ∈ bridge w) (xa : x ∈ a)
    (hv : v ∈ ws) (hb : b ∈ bridge v) (xb : x ∈ b) : w = v := by
  have eq := hm.2 w hw v hv
  rcases external_faces hm hw ha xa with ⟨l, u⟩ | ⟨l, u⟩ <;>
    rcases external_faces hm hv hb xb with ⟨m, t⟩ | ⟨m, t⟩
  · exact eq x u t
  · omega
  · omega
  · exact eq w.1 (.inl rfl) (.inl (u.trans t.symm))

private theorem face_count {us : List Cell} {ws : List Wire} (hm : Matching us ws) :
    AtMostTwo (faces us ws) := by
  intro x a b c ha hb hc xa xb xc
  simp only [faces, List.mem_append] at ha hb hc
  have base {t} := fun (h : t ∈ us.flatMap block) (hx : x ∈ t) => base_faces h hx
  have ext {t} := fun (h : t ∈ ws.flatMap bridge) => List.mem_flatMap.mp h
  by_cases lt : x.2 < 13
  · have base_eq {u v} (hu : u ∈ us.flatMap block) (hv : v ∈ us.flatMap block)
        (xu : x ∈ u) (xv : x ∈ v) (hs : x.2 < 5) : u = v := by
      obtain ⟨_, l, hl, xl, rfl⟩ := base hu xu
      obtain ⟨_, r, hr, xr, rfl⟩ := base hv xv
      rw [(table_counts ⟨_, lt⟩ _ hl _ hr xl xr).1 hs]
    have ext_lt {u} (hu : u ∈ ws.flatMap bridge) (xu : x ∈ u) : x.2 < 5 := by
      obtain ⟨w, hw, h⟩ := ext hu
      exact ((external_faces hm hw h xu).resolve_right (fun h => lt.not_ge h.1)).1
    have ext_eq {u v} (hu : u ∈ ws.flatMap bridge) (hv : v ∈ ws.flatMap bridge)
        (xu : x ∈ u) (xv : x ∈ v) : u = v := by
      obtain ⟨w, hw, h⟩ := ext hu
      obtain ⟨z, hz, k⟩ := ext hv
      have eq := external_unique hm hw h xu hz k xv
      subst z
      have ne := (hm.1 _ hw).1
      have first : x ≠ aux w.1 0 := fun eq => (by
        have h : x.2 = w.1.2 + 13 + 5 * 0 := congrArg Prod.snd eq
        omega)
      have second : x ≠ aux w.1 1 := fun eq => (by
        have h : x.2 = w.1.2 + 13 + 5 * 1 := congrArg Prod.snd eq
        omega)
      by_cases flag : w.2.2 = true
      · simp only [bridge, flag, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h k
        rcases h with rfl | rfl <;> rcases k with rfl | rfl <;> first
        | rfl
        | simp [first, second] at xu xv; exact (ne (by grind)).elim
      · simp [bridge, flag] at h k
        exact h.trans k.symm
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
    · obtain ⟨_, i, hi, xi, rfl⟩ := base ha xa
      obtain ⟨_, j, hj, xj, rfl⟩ := base hb xb
      obtain ⟨_, k, hk, xk, rfl⟩ := base hc xc
      rcases (table_counts ⟨_, lt⟩ _ hi _ hj xi xj).2 _ hk xk with rfl | rfl | rfl <;> simp
    · exact .inl (base_eq ha hb xa xb (ext_lt hc xc))
    · exact .inr (.inl (base_eq ha hc xa xc (ext_lt hb xb)))
    · exact .inr (.inr (ext_eq hb hc xb xc))
    · exact .inr (.inr (base_eq hb hc xb xc (ext_lt ha xa)))
    · exact .inr (.inl (ext_eq ha hc xa xc))
    · exact .inl (ext_eq ha hb xa xb)
    · exact .inl (ext_eq ha hb xa xb)
  · obtain ⟨w, hw, wa⟩ := ext (ha.resolve_left fun h => lt (base h xa).1)
    obtain ⟨v, hv, vb⟩ := ext (hb.resolve_left fun h => lt (base h xb).1)
    obtain ⟨z, hz, zc⟩ := ext (hc.resolve_left fun h => lt (base h xc).1)
    have ev := external_unique hm hw wa xa hv vb xb
    have ez := external_unique hm hw wa xa hz zc xc
    subst v z
    by_cases flag : w.2.2 = true <;> simp [bridge, flag] at wa vb zc <;> grind only

private theorem proper_three (f : Site → C) {a b c : Site} (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) : Proper f [a, b, c] ↔ Tri (f a) (f b) (f c) := by
  simp only [Proper, List.mem_cons, List.not_mem_nil, or_false, Tri]
  constructor
  · intro h
    exact ⟨h _ (.inl rfl) _ (.inr (.inl rfl)) ab, h _ (.inr (.inl rfl)) _ (.inr (.inr rfl)) bc,
      h _ (.inr (.inr rfl)) _ (.inl rfl) ac.symm⟩
  · rintro h _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) <;> grind

private theorem proper_block (f : Site → C) (u : Cell) :
    (∀ t ∈ block u, Proper f t) ↔
      Tri (f (u, 5)) (f (u, 6)) (f (u, 7)) ∧ Tri (f (u, 8)) (f (u, 9)) (f (u, 10)) ∧
      Tri (f (u, 5)) (f (u, 11)) (f (u, 2)) ∧ Tri (f (u, 11)) (f (u, 8)) (f (u, 0)) ∧
      Tri (f (u, 6)) (f (u, 12)) (f (u, 1)) ∧ Tri (f (u, 12)) (f (u, 9)) (f (u, 3)) ∧
      Tri (f (u, 7)) (f (u, 10)) (f (u, 4)) := by
  simp [block, table, proper_three]

private def Linked (f : Site → C) (w : Wire) : Prop :=
  if w.2.2 then f w.1 = f w.2.1 else f w.1 ≠ f w.2.1

private theorem proper_bridge (f : Site → C) {w : Wire}
    (hne : w.1 ≠ w.2.1) (hlt : w.2.1.2 < 5) : (∀ t ∈ bridge w, Proper f t) ↔
    if w.2.2 then Tri (f w.1) (f (aux w.1 0)) (f (aux w.1 1)) ∧
      Tri (f w.2.1) (f (aux w.1 0)) (f (aux w.1 1)) else f w.1 ≠ f w.2.1 := by
  have h (i) : w.1 ≠ aux w.1 i := fun eq => by
    have h : w.1.2 = w.1.2 + 13 + 5 * i := congrArg Prod.snd eq
    omega
  have k (i) : w.2.1 ≠ aux w.1 i := fun eq => by
    have h : w.2.1.2 = w.1.2 + 13 + 5 * i := congrArg Prod.snd eq
    omega
  have l : aux w.1 0 ≠ aux w.1 1 := by simp [aux]
  unfold bridge
  split
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true, proper_three f (h 0) (h 1) l, proper_three f (k 0) (k 1) l]
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    constructor
    · exact fun h => h _ (by simp) _ (by simp) hne
    · intro h x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      grind

private def Fits (us : List Cell) (ws : List Wire) (f : Site → C) : Prop :=
  (∀ u ∈ us, Signature (f (u, 0)) (f (u, 1)) (f (u, 2)) (f (u, 3)) (f (u, 4))) ∧
    ∀ w ∈ ws, Linked f w

private theorem fits_of_proper {us : List Cell} {ws : List Wire} (hm : Matching us ws)
    {f : Site → C} (h : ∀ t ∈ faces us ws, Proper f t) : Fits us ws f := by
  constructor
  · intro u hu
    apply (Pole.extend _ _ _ _ _).mpr
    exact ⟨_, _, _, _, _, _, _, _, (proper_block f u).mp fun t ht =>
      h _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hu, ht⟩))⟩
  · intro w hw
    obtain ⟨ne, bd⟩ := hm.1 _ hw
    have ht := (proper_bridge f ne (bd _ (.inr rfl)).2).mp fun t ht =>
      h _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hw, ht⟩))
    unfold Linked
    by_cases hflag : w.2.2 = true
    · simp only [hflag, ↓reduceIte] at ht ⊢
      exact (diamond _ _).mpr ⟨_, _, ht⟩
    · simpa [hflag] using ht

private theorem proper_of_fits {us : List Cell} {ws : List Wire} (hm : Matching us ws)
    {f : Site → C} (h : Fits us ws f) : ∃ g, ∀ t ∈ faces us ws, Proper g t := by
  classical
  have ex (u : Cell) : ∃ a b c d e z p q : C, u ∈ us →
      Tri a b c ∧ Tri d e z ∧ Tri a p (f (u, 2)) ∧ Tri p d (f (u, 0)) ∧
        Tri b q (f (u, 1)) ∧ Tri q e (f (u, 3)) ∧ Tri c z (f (u, 4)) := by
    by_cases hu : u ∈ us
    · obtain ⟨a, b, c, d, e, z, p, q, ht⟩ := (Pole.extend _ _ _ _ _).mp (h.1 u hu)
      exact ⟨a, b, c, d, e, z, p, q, fun _ => ht⟩
    · exact ⟨0, 0, 0, 0, 0, 0, 0, 0, fun e => (hu e).elim⟩
  choose a b c d e z p q hh using ex
  have pair (x : Site) : ∃ i j, Tri (f x) i j := by
    obtain ⟨i, j, ht, _⟩ := (diamond (f x) (f x)).mp rfl
    exact ⟨_, _, ht⟩
  choose i j hp using pair
  let g (v : Site) : C :=
    let u := v.1
    let k := v.2
    if k < 5 then f v else if k = 5 then a u else if k = 6 then b u else if k = 7 then c u
    else if k = 8 then d u else if k = 9 then e u else if k = 10 then z u
    else if k = 11 then p u else if k = 12 then q u
    else if k < 18 then i (u, k - 13) else j (u, k - 18)
  have old (x : Site) (hx : x.2 < 5) : g x = f x := by simp [g, hx]
  have first (x : Site) (hx : x.2 < 5) : g (aux x 0) = i x := by
    simp [g, aux, show x.2 + 13 < 18 by omega]
  have second (x : Site) (hx : x.2 < 5) : g (aux x 1) = j x := by
    simp [g, aux, show ¬ x.2 + 13 + 5 < 18 by omega, show x.2 + 13 + 5 - 18 = x.2 by omega]
  refine ⟨g, fun t ht => ?_⟩
  rcases List.mem_append.mp ht with h₁ | h₂
  · obtain ⟨u, hu, hb⟩ := List.mem_flatMap.mp h₁
    exact (proper_block g u).mpr (by simpa [g] using hh _ hu) t hb
  · obtain ⟨w, hw, hb⟩ := List.mem_flatMap.mp h₂
    obtain ⟨ne, bd⟩ := hm.1 _ hw
    have hl := (bd _ (.inl rfl)).2
    have hr := (bd _ (.inr rfl)).2
    apply (proper_bridge g ne hr).mpr _ t hb
    rw [old _ hl, old _ hr, first _ hl, second _ hl]
    have hw' := h.2 w hw
    unfold Linked at hw'
    by_cases flag : w.2.2 = true
    · simp only [flag, ↓reduceIte] at hw' ⊢
      exact ⟨hp _, hw' ▸ hp w.1⟩
    · simpa [flag] using hw'

private theorem poly_product {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {l : α → List β} {r : α → List γ} (hl : PolyRaw l) (hr : PolyRaw r) :
    PolyRaw fun x => l x ×ˢ r x :=
  PolyRaw.listFlatMap (f := fun x y => (r x).map (y, ·)) hl
    (PolyRaw.listMap (f := fun (t : α × β) (z : γ) => (t.2, z)) (PolyRaw.fst.comp hr)
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))

private theorem poly_block : PolyRaw block := by
  have f : PolyRaw fun q : Cell × List ℕ => q.2.map (q.1, ·) :=
    PolyRaw.listMap (f := fun (x : Cell × List ℕ) (i : ℕ) => (x.1, i)) PolyRaw.snd
      ((PolyRaw.fst.comp PolyRaw.fst).pair PolyRaw.snd)
  exact PolyRaw.listMap (f := fun (u : Cell) (l : List ℕ) => l.map (u, ·)) (PolyRaw.const table) f

private theorem poly_bridge : PolyRaw bridge := by
  have a : PolyRaw fun w : Wire => w.1 := PolyRaw.fst
  have b : PolyRaw fun w : Wire => w.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have extra (i : ℕ) : PolyRaw fun w : Wire => aux w.1 i :=
    (a.comp PolyRaw.fst).pair
      (((((a.comp PolyRaw.snd).pair (PolyRaw.const 13)).comp BinaryNatArith.natAdd_raw).pair
        (PolyRaw.const (5 * i))).comp BinaryNatArith.natAdd_raw)
  have side := (extra 0).cons (extra 1).singleton
  exact (PolyRaw.snd.comp PolyRaw.snd).ite
    ((a.cons side).cons (b.cons side).singleton) (a.cons b.singleton).singleton

private theorem poly_faces {u : Input → List Cell} {w : Input → List Wire}
    (hu : PolyRaw u) (hw : PolyRaw w) : PolyRaw fun p => faces (u p) (w p) :=
  (PolyRaw.listFlatMap (f := fun _ => block) hu (PolyRaw.snd.comp poly_block)).append
    (PolyRaw.listFlatMap (f := fun _ => bridge) hw (PolyRaw.snd.comp poly_bridge))

/-! ## Placing the windows -/

-- The last cell has index `4m + 3`; only the preceding cells need outgoing wires.
private def lastIdx (p : Input) : ℕ := 4 * p.2.length + 3

private def cells (p : Input) : List Cell := tracks p ×ˢ List.range (lastIdx p + 1)

private def sig (x : Var) (i : ℕ) : Site := ((x, i), 4)

private def chain (u : Cell) : List Wire :=
  [((u, 2), ((u.1, u.2 + 1), 0), true), ((u, 3), ((u.1, u.2 + 1), 1), true)]

private def positive (v : ℕ) : List Wire :=
  [(sig (v, 0) 1, sig (v, 1) 0, true), (sig (v, 1) 1, sig (v, 2) 0, true),
    (sig (v, 0) 0, sig (v, 2) 1, false)]

private def negative (e : ℕ × ℕ) (i c : ℕ) : List Wire :=
  [(sig (e.1, c) (4 * i + 6), sig (e.2, c) (4 * i + 5), true),
    (sig (e.1, c) (4 * i + 5), sig (e.2, c) (4 * i + 6), false)]

private def wires (p : Input) : List Wire :=
  (tracks p ×ˢ List.range (lastIdx p)).flatMap chain ++
  p.1.flatMap positive ++
  p.2.zipIdx.flatMap fun e => (List.range 3).flatMap fun c => negative e.1 e.2 c

private theorem mem_cells {p : Input} {x : Var} {i : ℕ} :
    (x, i) ∈ cells p ↔ x ∈ tracks p ∧ i ≤ lastIdx p := by
  simp [cells]

private theorem mem_wires {p : Input} {w : Wire} : w ∈ wires p ↔
    (∃ x ∈ tracks p, ∃ i < lastIdx p, w ∈ chain (x, i)) ∨
    (∃ v ∈ p.1, w ∈ positive v) ∨
    (∃ e i, (e, i) ∈ p.2.zipIdx ∧ ∃ c < 3, w ∈ negative e i c) := by
  simp only [wires, List.mem_append, List.mem_flatMap, Prod.exists, List.mem_product,
    List.mem_range, or_assoc, and_assoc]
  constructor
  · rintro (⟨x, c, i, hx, hi, h⟩ | h | h)
    · exact .inl ⟨x, c, hx, i, hi, h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (⟨x, c, hx, i, hi, h⟩ | h | h)
    · exact .inl ⟨x, c, i, hx, hi, h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)

private theorem wire_bound {p : Input} (hp : Valid p) {w : Wire} (hw : w ∈ wires p) :
    w.1 ≠ w.2.1 ∧ ∀ x, Uses w x → x.1 ∈ cells p ∧ x.2 < 5 := by
  rcases mem_wires.mp hw with ⟨x, hx, i, hi, h⟩ | ⟨v, hv, h⟩ | ⟨e, i, he, c, hc, h⟩
  · simp only [chain, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> constructor
    all_goals first | solve | simp
                     | rintro x (rfl | rfl) <;> simp [mem_cells, hx] <;> omega
  · simp only [positive, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> constructor
    all_goals first | solve | simp [sig]
                     | rintro x (rfl | rfl) <;> simp [sig, mem_cells, tracks, hv, lastIdx]
  · have hi : i < p.2.length := by simpa using (List.mem_zipIdx he).2.1
    have eq : e = p.2[i] := by simpa using (List.mem_zipIdx he).2.2
    obtain ⟨ha, hb, hn⟩ := hp.2.2 e (eq.symm ▸ List.getElem_mem hi)
    simp only [negative, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> constructor
    all_goals first | solve | simp [sig, hn]
                     | rintro x (rfl | rfl) <;>
                         simp [sig, mem_cells, tracks, ha, hb, hc, lastIdx] <;> omega

private theorem chain_unique {x y : Cell} {w v : Wire} {z : Site}
    (hw : w ∈ chain x) (hv : v ∈ chain y) (h : Uses w z) (k : Uses v z) : w = v := by
  rcases x with ⟨x, i⟩
  rcases y with ⟨y, j⟩
  simp only [chain, List.mem_cons, List.not_mem_nil, or_false] at hw hv
  rcases hw with rfl | rfl <;> rcases hv with rfl | rfl <;> grind [Uses]

private theorem positive_unique {x y : ℕ} {w v : Wire} {z : Site}
    (hw : w ∈ positive x) (hv : v ∈ positive y) (h : Uses w z) (k : Uses v z) : w = v := by
  simp only [positive, List.mem_cons, List.not_mem_nil, or_false] at hw hv
  rcases hw with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> grind [Uses, sig]

private theorem negative_unique {p : Input} (hp : Valid p) {e f : ℕ × ℕ} {i j c d : ℕ}
    {w v : Wire} {z : Site} (he : (e, i) ∈ p.2.zipIdx) (hf : (f, j) ∈ p.2.zipIdx)
    (hw : w ∈ negative e i c) (hv : v ∈ negative f j d) (h : Uses w z) (k : Uses v z) : w = v := by
  have hi : i < p.2.length := by simpa using (List.mem_zipIdx he).2.1
  have hj : j < p.2.length := by simpa using (List.mem_zipIdx hf).2.1
  have eq : e = p.2[i] := by simpa using (List.mem_zipIdx he).2.2
  have eq' : f = p.2[j] := by simpa using (List.mem_zipIdx hf).2.2
  have hn := (hp.2.2 e (eq.symm ▸ List.getElem_mem hi)).2.2
  have hij : i = j → e = f := by rintro rfl; exact eq.trans eq'.symm
  simp only [negative, List.mem_cons, List.not_mem_nil, or_false] at hw hv
  rcases hw with rfl | rfl <;> rcases hv with rfl | rfl <;> grind [Uses, sig]

private theorem wire_matching {p : Input} (hp : Valid p) : Matching (cells p) (wires p) := by
  refine ⟨fun _ => wire_bound hp, ?_⟩
  intro w hw v hv z h k
  have ch {u w} (a : w ∈ chain u) (b : Uses w z) : z.2 < 4 := by
    simp only [chain, List.mem_cons, List.not_mem_nil, or_false] at a
    rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> simp
  have pos {x w} (a : w ∈ positive x) (b : Uses w z) : z.2 = 4 ∧ z.1.2 ≤ 1 := by
    simp only [positive, List.mem_cons, List.not_mem_nil, or_false] at a
    rcases a with rfl | rfl | rfl <;> rcases b with rfl | rfl <;> simp [sig]
  have neg {e i c w} (a : w ∈ negative e i c) (b : Uses w z) : z.2 = 4 ∧ 5 ≤ z.1.2 := by
    simp only [negative, List.mem_cons, List.not_mem_nil, or_false] at a
    rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> simp [sig]
  rcases mem_wires.mp hw with ⟨x, _, i, _, hw⟩ | ⟨x, _, hw⟩ | ⟨e, i, he, c, _, hw⟩ <;>
    rcases mem_wires.mp hv with ⟨y, _, j, _, hv⟩ | ⟨y, _, hv⟩ | ⟨f, j, hf, d, _, hv⟩
  · exact chain_unique hw hv h k
  · have := ch hw h; have := pos hv k; omega
  · have := ch hw h; have := neg hv k; omega
  · have := pos hw h; have := ch hv k; omega
  · exact positive_unique hw hv h k
  · have := pos hw h; have := neg hv k; omega
  · have := neg hw h; have := ch hv k; omega
  · have := neg hw h; have := pos hv k; omega
  · exact negative_unique hp he hf hw hv h k

private theorem poly_clock (n : ℕ) : PolyRaw fun p : Input => List.range (4 * p.2.length + n) := by
  have h : PolyRaw fun p : Input => List.range 4 ×ˢ p.2 :=
    poly_product (PolyRaw.const (List.range 4)) PolyRaw.snd
  apply ((h.append (PolyRaw.const (List.replicate n (0, 0, 0)))).comp PolyRaw.rangeLength).congr
  intro x
  simp [List.length_product]

private theorem poly_cells : PolyRaw cells := by
  apply (poly_product poly_tracks (poly_clock 4)).congr
  intro p
  simp [cells, lastIdx, Nat.add_assoc]

private theorem poly_chain : PolyRaw chain := by
  have next : PolyRaw fun u : Cell => (u.1, u.2 + 1) :=
    PolyRaw.fst.pair (PolyRaw.snd.comp PolyRaw.succ)
  have mk (a b : ℕ) : PolyRaw fun u : Cell => ((u, a), ((u.1, u.2 + 1), b), true) :=
    (PolyRaw.id.pair (PolyRaw.const a)).pair
      ((next.pair (PolyRaw.const b)).pair (PolyRaw.const true))
  exact (mk 2 0).cons (mk 3 1).singleton

private theorem poly_positive : PolyRaw positive := by
  have out (c i : ℕ) : PolyRaw fun v : ℕ => sig (v, c) i :=
    ((PolyRaw.id.pair (PolyRaw.const c)).pair (PolyRaw.const i)).pair (PolyRaw.const 4)
  have mk (c i d j : ℕ) (b : Bool) := (out c i).pair ((out d j).pair (PolyRaw.const b))
  exact (mk 0 1 1 0 true).cons ((mk 1 1 2 0 true).cons (mk 0 0 2 1 false).singleton)

private theorem poly_negative : PolyRaw fun t : ((ℕ × ℕ) × ℕ) × ℕ =>
    negative t.1.1 t.1.2 t.2 := by
  let T := ((ℕ × ℕ) × ℕ) × ℕ
  have idx : PolyRaw fun q : T => q.1.2 := PolyRaw.fst.comp PolyRaw.snd
  have base : PolyRaw fun q : T => 4 * q.1.2 :=
    ((PolyRaw.const 4).pair idx).comp BinaryNatArith.natMul_raw
  have e : PolyRaw fun q : T => q.1.1 := PolyRaw.fst.comp PolyRaw.fst
  have out {v : T → ℕ} (hv : PolyRaw v) (k : ℕ) : PolyRaw fun q : T =>
      sig (v q, q.2) (4 * q.1.2 + k) :=
    ((hv.pair PolyRaw.snd).pair ((base.pair (PolyRaw.const k)).comp BinaryNatArith.natAdd_raw)).pair
      (PolyRaw.const 4)
  have a := out (e.comp PolyRaw.fst)
  have b := out (e.comp PolyRaw.snd)
  exact ((a 6).pair ((b 5).pair (PolyRaw.const true))).cons
    ((a 5).pair ((b 6).pair (PolyRaw.const false))).singleton

private theorem poly_wires : PolyRaw wires := by
  have path := PolyRaw.listFlatMap (f := fun _ => chain)
    (poly_product poly_tracks (poly_clock 3)) (PolyRaw.snd.comp poly_chain)
  have pos : PolyRaw fun p : Input => p.1.flatMap positive :=
    PolyRaw.listFlatMap (f := fun _ => positive) PolyRaw.fst (PolyRaw.snd.comp poly_positive)
  have neg : PolyRaw fun t : (ℕ × ℕ) × ℕ => (List.range 3).flatMap (negative t.1 t.2) :=
    PolyRaw.listFlatMap (f := fun (t : (ℕ × ℕ) × ℕ) => negative t.1 t.2)
      (PolyRaw.const (List.range 3)) poly_negative
  exact (path.append pos).append (PolyRaw.listFlatMapIdx (f := fun (_ : Input) (t : (ℕ × ℕ) × ℕ) =>
    (List.range 3).flatMap (negative t.1 t.2)) PolyRaw.snd (PolyRaw.snd.comp neg))

/-! ## Reading the chains -/

private def mixed (f : Site → C) (x : Var) (i : ℕ) := f ((x, i), 0) ≠ f ((x, i), 1)

private theorem at_cell {p : Input} {f : Site → C} (hf : Fits (cells p) (wires p) f)
    {x : Var} (hx : x ∈ tracks p) {i : ℕ} (hi : i < lastIdx p) :
    Signature (f ((x, i), 0)) (f ((x, i), 1)) (f ((x, i + 1), 0)) (f ((x, i + 1), 1))
      (f (sig x i)) := by
  have h := hf.1 (x, i) (mem_cells.mpr ⟨hx, hi.le⟩)
  have a : f ((x, i), 2) = f ((x, i + 1), 0) :=
    hf.2 (((x, i), 2), ((x, i + 1), 0), true)
      (mem_wires.mpr (.inl ⟨x, hx, i, hi, by simp [chain]⟩))
  have b : f ((x, i), 3) = f ((x, i + 1), 1) :=
    hf.2 (((x, i), 3), ((x, i + 1), 1), true)
      (mem_wires.mpr (.inl ⟨x, hx, i, hi, by simp [chain]⟩))
  rw [← a, ← b]
  exact h

private theorem mixed_iff {p : Input} {f : Site → C} (hf : Fits (cells p) (wires p) f)
    {x : Var} (hx : x ∈ tracks p) (i : ℕ) (hi : i ≤ lastIdx p) :
    mixed f x i ↔ (i % 2 = 0 ↔ mixed f x 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have toggle : mixed f x (i + 1) ↔ ¬ mixed f x i := by
      have h := at_cell hf hx hi
      unfold mixed
      rcases h with ⟨a, b⟩ | ⟨a, b⟩
      · simp [a, b.1]
      · simp [b, a.1]
    rw [toggle, ih (by omega)]
    have : (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega
    rw [this]
    tauto

private theorem same_signal {p : Input} {f : Site → C} (hf : Fits (cells p) (wires p) f)
    {x : Var} (hx : x ∈ tracks p) (i : ℕ) (hi : i + 1 < lastIdx p) (hm : mixed f x (i + 1)) :
    f (sig x i) = f (sig x (i + 1)) := by
  rcases at_cell hf hx (show i < lastIdx p by omega) with ⟨_, a⟩ | ⟨_, a⟩
  · rcases at_cell hf hx hi with ⟨b, _⟩ | ⟨b, _⟩
    · exact (hm b).elim
    · exact a.unique b
  · exact (hm a).elim

private theorem paint_of_fits {p : Input} (hp : Valid p) {f : Site → C}
    (hf : Fits (cells p) (wires p) f) : Paintable p := by
  have pos (v) (hv : v ∈ p.1) : ∃ c : C, mixed f (v, c.val) 0 := by
    by_contra! h
    have pair (c : C) : f (sig (v, c.val) 0) = f (sig (v, c.val) 1) := by
      have hx : (v, c.val) ∈ tracks p := List.mem_product.mpr ⟨hv, List.mem_range.mpr c.isLt⟩
      have hi : 1 < lastIdx p := by unfold lastIdx; omega
      apply same_signal hf hx 0 hi
      exact (mixed_iff hf hx 1 hi.le).mpr (by simp [h c])
    have a : f (sig (v, 0) 1) = f (sig (v, 1) 0) :=
      hf.2 (sig (v, 0) 1, sig (v, 1) 0, true)
        (mem_wires.mpr (.inr (.inl ⟨v, hv, by simp [positive]⟩)))
    have b : f (sig (v, 1) 1) = f (sig (v, 2) 0) :=
      hf.2 (sig (v, 1) 1, sig (v, 2) 0, true)
        (mem_wires.mpr (.inr (.inl ⟨v, hv, by simp [positive]⟩)))
    have n : f (sig (v, 0) 0) ≠ f (sig (v, 2) 1) :=
      hf.2 (sig (v, 0) 0, sig (v, 2) 1, false)
        (mem_wires.mpr (.inr (.inl ⟨v, hv, by simp [positive]⟩)))
    exact n ((pair 0).trans (a.trans ((pair 1).trans (b.trans (pair 2)))))
  have choose_color (v) : ∃ c : C, v ∈ p.1 → mixed f (v, c.val) 0 := by
    by_cases hv : v ∈ p.1
    · obtain ⟨c, hc⟩ := pos v hv
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (hv h).elim⟩
  choose g hg using choose_color
  refine ⟨g, fun e he eq => ?_⟩
  obtain ⟨hu, hv, _⟩ := hp.2.2 e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  let e := p.2[i]
  have mem : (e, i) ∈ p.2.zipIdx := by
    have h : i < p.2.zipIdx.length := by simpa using hi
    simpa [e] using List.getElem_mem h
  let c := (g e.1).val
  have hc : c < 3 := (g e.1).isLt
  have neg (w) (hw : w ∈ negative e i c) : Linked f w :=
    hf.2 w (mem_wires.mpr (.inr (.inr ⟨_, _, mem, c, hc, hw⟩)))
  have a : f (sig (e.1, c) (4 * i + 6)) = f (sig (e.2, c) (4 * i + 5)) :=
    neg (sig (e.1, c) (4 * i + 6), sig (e.2, c) (4 * i + 5), true) (by simp [negative])
  have b : f (sig (e.1, c) (4 * i + 5)) ≠ f (sig (e.2, c) (4 * i + 6)) :=
    neg (sig (e.1, c) (4 * i + 5), sig (e.2, c) (4 * i + 6), false) (by simp [negative])
  have pair (v : ℕ) (h : v ∈ p.1) (hgc : c = (g v).val) :
      f (sig (v, c) (4 * i + 5)) = f (sig (v, c) (4 * i + 6)) := by
    have hx : (v, c) ∈ tracks p := List.mem_product.mpr ⟨h, List.mem_range.mpr hc⟩
    have hb : 4 * i + 6 < lastIdx p := by unfold lastIdx; omega
    apply same_signal hf hx (4 * i + 5) hb
    apply (mixed_iff hf hx (4 * i + 6) hb.le).mpr
    exact iff_of_true (by omega) (hgc.symm ▸ hg v h)
  exact b ((pair e.1 hu rfl).trans (a.trans (pair e.2 hv (congrArg Fin.val eq))))

/-! ## Extending a three-coloring -/

-- At a positive clause the boundary colors switch from zero to one at the chosen
-- color. At an edge clause they switch at the first available negative literal.
private def leftBit (p : Input) (g : ℕ → C) (x : Var) (j : ℕ) : C :=
  if j = 0 then if (g x.1).val < x.2 then 1 else 0
  else
    let u := (p.2[j - 1]?.getD (0, 0)).1
    if x.1 = u ∨ (g u).val = x.2 then 0 else 1

private def rightBit (p : Input) (g : ℕ → C) (x : Var) (j : ℕ) : C :=
  if j = 0 then if (g x.1).val ≤ x.2 then 1 else 0
  else
    let u := (p.2[j - 1]?.getD (0, 0)).1
    if x.1 = u ∧ (g u).val = x.2 then 0 else 1

-- A mixed connector supplies the missing color to its incident cells. Connector
-- two serves the second positive port but the first negative port. The last cell
-- of each window has no clause connection, so adjacent windows are independent.
private def carry (p : Input) (g : ℕ → C) (x : Var) (i : ℕ) : C :=
  if i % 4 = 3 ∨ (i % 4 = 2 ∧ i / 4 = 0) then rightBit p g x (i / 4)
  else leftBit p g x (i / 4)

private def active (g : ℕ → C) (x : Var) (i : ℕ) : Prop :=
  i % 2 = 0 ↔ (g x.1).val = x.2

private instance instActive (g : ℕ → C) (x : Var) (i : ℕ) : Decidable (active g x i) := by
  unfold active
  infer_instance

private def output (p : Input) (g : ℕ → C) (x : Var) (i : ℕ) : C :=
  if active g x i then carry p g x i else carry p g x (i + 1)

private def pairColor (p : Input) (g : ℕ → C) (x : Var) (i : ℕ) (side : C) : C :=
  if active g x i then carry p g x i + side else 0

private def paint (p : Input) (g : ℕ → C) (s : Site) : C :=
  let x := s.1.1
  let i := s.1.2
  if s.2 = 0 then pairColor p g x i 1 else if s.2 = 1 then pairColor p g x i 2
  else if s.2 = 2 then pairColor p g x (i + 1) 1 else if s.2 = 3 then pairColor p g x (i + 1) 2
  else output p g x i

private theorem cell_paint (p : Input) (g : ℕ → C) (x : Var) (i : ℕ) :
    Signature (paint p g ((x, i), 0)) (paint p g ((x, i), 1)) (paint p g ((x, i), 2))
      (paint p g ((x, i), 3)) (paint p g ((x, i), 4)) := by
  have tri : ∀ c : C, Tri (c + 1) (c + 2) c := by unfold Tri; decide
  have toggle : active g x (i + 1) ↔ ¬ active g x i := by
    have : (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega
    unfold active
    rw [this]
    tauto
  by_cases h : active g x i
  · right
    have n := mt toggle.mp (not_not.mpr h)
    simp [paint, pairColor, output, h, n, tri]
  · left
    have n := toggle.mpr h
    simp [paint, pairColor, output, h, n, tri]

private theorem positive_paint (p : Input) (g : ℕ → C) (v : ℕ) :
    ∀ w ∈ positive v, Linked (paint p g) w := by
  have h₀ (c) : paint p g (sig (v, c) 0) = if (g v).val < c then 1 else 0 := by
    change output _ _ _ _ = _
    simp [sig, output, carry, leftBit]
    rfl
  have h₁ (c) : paint p g (sig (v, c) 1) = if (g v).val ≤ c then 1 else 0 := by
    change output _ _ _ _ = _
    by_cases h : (g v).val = c
    · simp [sig, output, carry, rightBit, active, h]
    · simp [sig, output, carry, leftBit, active, h,
        show (g v).val < c ↔ (g v).val ≤ c by omega]
  intro w hw
  simp only [positive, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;>
    simp [Linked, h₀, h₁, show (g v).val ≤ 2 by omega]

private theorem negative_paint {p : Input} {g : ℕ → C} (hg : ∀ e ∈ p.2, g e.1 ≠ g e.2)
    (i : ℕ) (hi : i < p.2.length) (c : ℕ) :
    ∀ w ∈ negative p.2[i] i c, Linked (paint p g) w := by
  let e := p.2[i]
  have ne : g e.1 ≠ g e.2 := hg _ (List.getElem_mem hi)
  have hn : e.2 ≠ e.1 := fun h => ne (congrArg g h.symm)
  have h₅ (v) : paint p g (sig (v, c) (4 * i + 5)) = leftBit p g (v, c) (i + 1) := by
    change output _ _ _ _ = _
    simp [sig, output, carry, show (4 * i + 5) % 4 = 1 by omega,
      show (4 * i + 6) % 4 = 2 by omega, show (4 * i + 5) / 4 = i + 1 by omega,
      show (4 * i + 6) / 4 = i + 1 by omega]
  have h₆ (v) : paint p g (sig (v, c) (4 * i + 6)) =
      if (g v).val = c then leftBit p g (v, c) (i + 1) else rightBit p g (v, c) (i + 1) := by
    change output _ _ _ _ = _
    simp [sig, output, active, carry, show (4 * i + 6) % 2 = 0 by omega,
      show (4 * i + 6) % 4 = 2 by omega, show (4 * i + 7) % 4 = 3 by omega,
      show (4 * i + 6) / 4 = i + 1 by omega, show (4 * i + 7) / 4 = i + 1 by omega]
  have eq : p.2[i] = e := rfl
  have left : leftBit p g (e.1, c) (i + 1) = 0 := by simp [leftBit, hi, eq]
  have mid : leftBit p g (e.2, c) (i + 1) = if (g e.1).val = c then 0 else 1 := by
    simp [leftBit, hi, eq, hn]
  have a : rightBit p g (e.1, c) (i + 1) = if (g e.1).val = c then 0 else 1 := by
    simp [rightBit, hi, eq]
  have b : rightBit p g (e.2, c) (i + 1) = 1 := by simp [rightBit, hi, eq, hn]
  intro w hw
  rw [eq] at hw
  simp only [negative, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · simp [Linked, h₅, h₆, left, mid, a]
  · have hne : (g e.1).val ≠ (g e.2).val := mt Fin.ext ne
    simp [Linked, h₅, h₆, left, mid, b]
    split_ifs <;> grind

private theorem fits_of_paint {p : Input} (hp : Paintable p) :
    ∃ f, Fits (cells p) (wires p) f := by
  obtain ⟨g, hg⟩ := hp
  refine ⟨paint p g, fun u _ => cell_paint p g u.1 u.2, ?_⟩
  intro w hw
  rcases mem_wires.mp hw with ⟨x, _, i, _, h⟩ | ⟨v, _, h⟩ | ⟨e, i, he, c, _, h⟩
  · simp only [chain, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  · exact positive_paint p g v w h
  · have hi : i < p.2.length := by simpa using (List.mem_zipIdx he).2.1
    have eq : e = p.2[i] := by simpa using (List.mem_zipIdx he).2.2
    subst e
    exact negative_paint hg i hi c w h

private def network (p : Input) : GraphColoringInstance :=
  emit (vertices (cells p)) (share (faces (cells p) (wires p))) 3

private theorem poly_network : PolyRaw network :=
  poly_emit (r := fun p => share (faces (cells p) (wires p)))
    (poly_product poly_cells (PolyRaw.const (List.range 23)))
    (poly_share (poly_faces poly_cells poly_wires)) (PolyRaw.const 3)

/-- If a fixed finite graph `H` contains an induced claw, SAT reduces in polynomial time
by a many-one reduction to coloring `H`-free graphs. -/
public theorem clawReduction {h : ℕ} (H : SimpleGraph (Fin h)) (hc : ¬ H.IsClawFree) :
    PolyManyOneRed Cslib.CookLevin.satDec (chromaticNumberHFreeGraphsDec H) := by
  refine fromLists H network poly_network fun p hp => ?_
  have hm := wire_matching hp
  have hs := no_claw (vertices (cells p)) _ (face_count hm)
  have hv : p.1.Nodup := hp.1.symm ▸ List.nodup_range
  have hn : (vertices (cells p)).Nodup :=
    ((hv.product List.nodup_range).product List.nodup_range).product List.nodup_range
  refine ⟨⟨emit_wf _ _ _, by change 0 < 3; decide, fun e => hc (hs.of_isIndContained e)⟩, ?_⟩
  unfold network
  rw [proper_iff hn (face_bound hm)]
  constructor
  · rintro ⟨f, h⟩
    exact paint_of_fits hp (fits_of_proper hm h)
  · intro h
    obtain ⟨f, hf⟩ := fits_of_paint h
    exact proper_of_fits hm hf

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs
