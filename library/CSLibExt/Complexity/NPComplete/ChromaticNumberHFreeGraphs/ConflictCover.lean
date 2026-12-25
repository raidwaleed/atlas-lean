/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs.Carrier

/-!
# A sparse cover instance for three-coloring

Give each vertex-color pair an odd path. Each conflict has its own even position on
the paths and adds a three-edge link. A minimum cover on a path misses all its even
positions. Two such paths cannot be in conflict without paying for an extra link vertex.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs.Cover

open Cslib.Complexity.PolynomialEncoding

/-- A path is named by its vertex and its candidate color. -/
abbrev Track := ℕ × ℕ

/-- A track name, a tag and a position. Tag zero is reserved for path vertices. -/
abbrev Point := Track × ℕ × ℕ

/-- A root graph is specified by its list of oriented edges. -/
abbrev Root := List (Point × Point)

/-- Incompatible choices: two colors of one vertex or one color on adjacent vertices. -/
def conflicts (p : Input) : List (Track × Track) :=
  (p.1.flatMap fun v => [((v, 0), (v, 1)), ((v, 1), (v, 2)), ((v, 2), (v, 0))]) ++
    p.2.flatMap fun e => [((e.1, 0), (e.2, 0)), ((e.1, 1), (e.2, 1)), ((e.1, 2), (e.2, 2))]

/-- The vertex at position `i` of track `x`. -/
def pathPt (x : Track) (i : ℕ) : Point := (x, 0, i)

/-- The label of a link vertex uses the tag `side + 1`. Sides zero and one give the two
internal vertices of link `i`. -/
def linkPt (i side : ℕ) : Point := ((0, 0), side + 1, i)

/-- Path edges and links, with a separate pair of ports for each listed conflict. -/
def root (p : Input) : Root :=
  let es := conflicts p
  ((tracks p).flatMap fun x => (List.range (es.length + es.length)).map fun i =>
    (pathPt x i, pathPt x (i + 1))) ++
  es.zipIdx.flatMap fun t =>
    [(pathPt t.1.1 (2 * t.2), linkPt t.2 0), (linkPt t.2 0, linkPt t.2 1),
      (linkPt t.2 1, pathPt t.1.2 (2 * t.2))]

/-- One unit per conflict, a minimum cover per path and two extra units per vertex. -/
def budget (p : Input) : ℕ :=
  (tracks p).length * (conflicts p).length + (conflicts p).length + 2 * p.1.length

/-- The list contains an edge in either orientation. -/
def Joined (r : Root) (a b : Point) : Prop := (a, b) ∈ r ∨ (b, a) ∈ r

/-- The root is simple, subcubic and contains no triangle or square. -/
structure Sparse (r : Root) : Prop where
  nodup : r.Nodup
  oriented : ∀ a b, (a, b) ∈ r → (b, a) ∉ r
  degree : ∀ x a b c d, Joined r x a → Joined r x b → Joined r x c → Joined r x d →
    ¬ [a, b, c, d].Nodup
  triangle : ∀ x a b, Joined r x a → Joined r x b → ¬ Joined r a b
  square : ∀ x y a b, Joined r x a → Joined r x b → Joined r y a → Joined r y b →
    x = y ∨ a = b

/-- There is a set of at most `k` points meeting every edge. -/
def Covered (r : Root) (k : ℕ) : Prop :=
  ∃ s : Finset Point, s.card ≤ k ∧ ∀ e ∈ r, e.1 ∈ s ∨ e.2 ∈ s

private theorem poly_conflicts : PolyRaw conflicts := by
  have a : PolyRaw fun q : Input × ℕ => (q.2, 0) := PolyRaw.snd.pair (PolyRaw.const 0)
  have b : PolyRaw fun q : Input × ℕ => (q.2, 1) := PolyRaw.snd.pair (PolyRaw.const 1)
  have c : PolyRaw fun q : Input × ℕ => (q.2, 2) := PolyRaw.snd.pair (PolyRaw.const 2)
  have e (i : ℕ) : PolyRaw fun q : Input × (ℕ × ℕ) => ((q.2.1, i), (q.2.2, i)) :=
    ((PolyRaw.snd.comp PolyRaw.fst).pair (PolyRaw.const i)).pair
      ((PolyRaw.snd.comp PolyRaw.snd).pair (PolyRaw.const i))
  exact PolyRaw.append
    (PolyRaw.listFlatMap (f := fun _ v => [((v, 0), (v, 1)), ((v, 1), (v, 2)), ((v, 2), (v, 0))])
      PolyRaw.fst ((a.pair b).cons ((b.pair c).cons (c.pair a).singleton)))
    (PolyRaw.listFlatMap (f := fun (_ : Input) (uv : ℕ × ℕ) =>
      [((uv.1, 0), (uv.2, 0)), ((uv.1, 1), (uv.2, 1)), ((uv.1, 2), (uv.2, 2))])
      PolyRaw.snd ((e 0).cons ((e 1).cons (e 2).singleton)))

/-- Constructing the edge list takes raw polynomial time in the listed input. -/
theorem poly_root : PolyRaw root := by
  have clock : PolyRaw fun p : Input =>
      List.range ((conflicts p).length + (conflicts p).length) := by
    apply ((poly_conflicts.append poly_conflicts).comp PolyRaw.rangeLength).congr
    intro p
    simp
  have paths : PolyRaw fun p : Input => (tracks p).flatMap fun x =>
      (List.range ((conflicts p).length + (conflicts p).length)).map fun i =>
        (pathPt x i, pathPt x (i + 1)) := by
    have point {f : (Input × Track) × ℕ → ℕ} (hf : PolyRaw f) :
        PolyRaw fun q => pathPt q.1.2 (f q) :=
      (PolyRaw.fst.comp PolyRaw.snd).pair ((PolyRaw.const 0).pair hf)
    have pp : PolyRaw fun q : (Input × Track) × ℕ =>
        (pathPt q.1.2 q.2, pathPt q.1.2 (q.2 + 1)) :=
      (point PolyRaw.snd).pair (point (PolyRaw.snd.comp PolyRaw.succ))
    exact PolyRaw.listFlatMap (f := fun (p : Input) (x : Track) =>
      (List.range ((conflicts p).length + (conflicts p).length)).map fun i =>
        (pathPt x i, pathPt x (i + 1))) poly_tracks
      (PolyRaw.listMap (f := fun (q : Input × Track) (i : ℕ) =>
        (pathPt q.2 i, pathPt q.2 (i + 1))) (PolyRaw.fst.comp clock) pp)
  let T := Input × (Track × Track) × ℕ
  have idx : PolyRaw fun q : T => q.2.2 := PolyRaw.snd.comp PolyRaw.snd
  have double : PolyRaw fun q : T => 2 * q.2.2 :=
    ((PolyRaw.const 2).pair idx).comp BinaryNatArith.natMul_raw
  have left : PolyRaw fun q : T => pathPt q.2.1.1 (2 * q.2.2) :=
    ((PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.fst).pair ((PolyRaw.const 0).pair double)
  have right : PolyRaw fun q : T => pathPt q.2.1.2 (2 * q.2.2) :=
    ((PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.snd).pair ((PolyRaw.const 0).pair double)
  have link (i : ℕ) : PolyRaw fun q : T => linkPt q.2.2 i :=
    (PolyRaw.const (0, 0)).pair ((PolyRaw.const (i + 1)).pair idx)
  exact paths.append (PolyRaw.listFlatMapIdx (f := fun (_ : Input) (t : (Track × Track) × ℕ) =>
    [(pathPt t.1.1 (2 * t.2), linkPt t.2 0), (linkPt t.2 0, linkPt t.2 1),
      (linkPt t.2 1, pathPt t.1.2 (2 * t.2))]) poly_conflicts
    ((left.pair (link 0)).cons (((link 0).pair (link 1)).cons ((link 1).pair right).singleton)))

/-- Computing the cover budget takes raw polynomial time in the listed input. -/
theorem poly_budget : PolyRaw budget := by
  have hm := poly_conflicts.comp PolyRaw.length
  have hr := poly_tracks.comp PolyRaw.length
  have hn : PolyRaw fun p : Input => p.1.length := PolyRaw.fst.comp PolyRaw.length
  have base := ((hr.pair hm).comp BinaryNatArith.natMul_raw).pair hm
  exact ((base.comp BinaryNatArith.natAdd_raw).pair
    (((PolyRaw.const 2).pair hn).comp BinaryNatArith.natMul_raw)).comp BinaryNatArith.natAdd_raw

private theorem conflict_spec {p : Input} (hp : Valid p) {e : Track × Track}
    (he : e ∈ conflicts p) : e.1 ∈ tracks p ∧ e.2 ∈ tracks p ∧ e.1 ≠ e.2 := by
  simp only [conflicts, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with ⟨v, hv, rfl | rfl | rfl⟩ | ⟨uv, hu, h⟩
  · simp [tracks, hv]
  · simp [tracks, hv]
  · simp [tracks, hv]
  obtain ⟨ha, hb, hn⟩ := hp.2.2 uv hu
  rcases h with rfl | rfl | rfl <;> simp [tracks, ha, hb, hn]

private theorem tracks_nodup {p : Input} (hp : Valid p) : (tracks p).Nodup := by
  have h : p.1.Nodup := hp.1.symm ▸ List.nodup_range
  exact h.product (by decide)

private theorem root_nodup {p : Input} (hp : Valid p) : (root p).Nodup := by
  unfold root
  dsimp only
  refine List.nodup_append.mpr ⟨List.nodup_flatMap.mpr ⟨?_, ?_⟩,
    List.nodup_flatMap.mpr ⟨?_, ?_⟩, ?_⟩
  · intro x _
    exact List.nodup_range.map (by intro i j; simp [pathPt])
  · apply (tracks_nodup hp).imp
    intro x y h
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨i, _, rfl⟩ ⟨j, _, he⟩
    simp [pathPt, h.symm] at he
  · intro t _
    simp [pathPt, linkPt]
  · have hn : ((conflicts p).zipIdx.map Prod.snd).Nodup := by simp [List.nodup_range']
    rw [List.Nodup, List.pairwise_map] at hn
    apply hn.imp
    intro x y h
    simp only [Function.onFun, List.disjoint_left, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) <;> simp [pathPt, linkPt, h]
  · simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ ⟨x, _, i, _, rfl⟩ _ ⟨y, _, rfl | rfl | rfl⟩ <;> simp [pathPt, linkPt]

-- Extend the input conflict list with a harmless default. This lets the local analysis
-- ignore bounds; even positions of the infinite tracks are still used at most once.
private def ends (p : Input) (i : ℕ) : Track × Track :=
  (conflicts p)[i]?.getD ((0, 0), (0, 1))

private theorem ends_ne {p : Input} (hp : Valid p) (i : ℕ) :
    (ends p i).1 ≠ (ends p i).2 := by
  by_cases h : i < (conflicts p).length
  · simpa [ends, h] using (conflict_spec hp (List.getElem_mem h)).2.2
  · simp [ends, List.getElem?_eq_none (not_lt.mp h)]

private def Step (p : Input) (x y : Point) : Prop :=
  (x.2.1 = 0 ∧ y.2.1 = 0 ∧ x.1 = y.1 ∧ y.2.2 = x.2.2 + 1) ∨
  (x = pathPt (ends p y.2.2).1 (2 * y.2.2) ∧ y = linkPt y.2.2 0) ∨
  (x = linkPt x.2.2 0 ∧ y = linkPt x.2.2 1) ∨
  (x = linkPt x.2.2 1 ∧ y = pathPt (ends p x.2.2).2 (2 * x.2.2))

private theorem step_of_mem {p : Input} {x y : Point} (h : (x, y) ∈ root p) : Step p x y := by
  simp only [root, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨t, _, i, _, rfl, rfl⟩ | ⟨⟨e, i⟩, hi, h⟩
  · exact .inl ⟨rfl, rfl, rfl, rfl⟩
  · have hl : i < (conflicts p).length := by simpa using (List.mem_zipIdx hi).2.1
    have he : e = ends p i := by simpa [ends, hl] using (List.mem_zipIdx hi).2.2
    subst e
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact .inr (.inr (.inr ⟨rfl, rfl⟩))

private def Near (p : Input) (x y : Point) : Prop := Step p x y ∨ Step p y x

private theorem Near.symm {p : Input} {x y : Point} (h : Near p x y) : Near p y x :=
  Or.symm h

private theorem near_of_joined {p : Input} {x y : Point} (h : Joined (root p) x y) :
    Near p x y := h.imp step_of_mem step_of_mem

private theorem unique_link {p : Input} (hp : Valid p) {x y z : Point}
    (h : Near p x y) (k : Near p x z) (hy : y.2.1 ≠ 0) (hz : z.2.1 ≠ 0) : y = z := by
  have he := ends_ne hp y.2.2
  simp only [Near, Step, pathPt, linkPt, Prod.ext_iff] at h k ⊢
  grind

private theorem inner_unique {p : Input} {x y z : Point}
    (h : Near p x y) (k : Near p x z) (hx : x.2.1 ≠ 0) (hy : y.2.1 = 0) (hz : z.2.1 = 0) :
    y = z := by
  simp only [Near, Step, pathPt, linkPt, Prod.ext_iff] at h k ⊢
  grind

private theorem near_path {p : Input} {x y : Point} (h : Near p x y)
    (hx : x.2.1 = 0) (hy : y.2.1 = 0) :
    x.1 = y.1 ∧ (x.2.2 + 1 = y.2.2 ∨ y.2.2 + 1 = x.2.2) := by
  simp only [Near, Step, pathPt, linkPt, Prod.ext_iff] at h ⊢
  grind

private theorem near_even {p : Input} {x y : Point} (h : Near p x y)
    (hx : x.2.1 = 0) (hy : y.2.1 ≠ 0) : x.2.2 = 2 * y.2.2 := by
  simp only [Near, Step, pathPt, linkPt, Prod.ext_iff] at h
  grind

private theorem near_ne {p : Input} {x y : Point} (h : Near p x y) : x ≠ y := by
  rintro rfl
  simp only [Near, Step, pathPt, linkPt, Prod.ext_iff] at h
  grind

private theorem no_triangle {p : Input} (hp : Valid p) {x y z : Point}
    (h : Near p x y) (k : Near p x z) (l : Near p y z) : False := by
  by_cases hx : x.2.1 = 0 <;> by_cases hy : y.2.1 = 0 <;> by_cases hz : z.2.1 = 0
  · have h₁ := (near_path h hx hy).2
    have h₂ := (near_path k hx hz).2
    have h₃ := (near_path l hy hz).2
    omega
  · exact near_ne h (inner_unique k.symm l.symm hz hx hy)
  · exact near_ne k (inner_unique h.symm l hy hx hz)
  · exact near_ne l (unique_link hp h k hy hz)
  · exact near_ne l (inner_unique h k hx hy hz)
  · exact near_ne k (unique_link hp h.symm l hx hz)
  · exact near_ne h (unique_link hp k.symm l.symm hx hy)
  · exact near_ne l (unique_link hp h k hy hz)

private theorem no_square {p : Input} (hp : Valid p) {x y a b : Point}
    (xa : Near p x a) (xb : Near p x b) (ya : Near p y a) (yb : Near p y b) : x = y ∨ a = b := by
  by_cases h : a.2.1 ≠ 0 ∧ b.2.1 ≠ 0
  · exact .inr (unique_link hp xa xb h.1 h.2)
  by_cases k : x.2.1 ≠ 0 ∧ y.2.1 ≠ 0
  · exact .inl (unique_link hp xa.symm ya.symm k.1 k.2)
  by_cases i : x.2.1 = 0 ∧ y.2.1 = 0
  · by_cases ha : a.2.1 = 0
    · by_cases hb : b.2.1 = 0
      · have p₁ := near_path xa i.1 ha
        have p₂ := near_path xb i.1 hb
        have p₃ := near_path ya i.2 ha
        have p₄ := near_path yb i.2 hb
        by_cases eq : x.2.2 = y.2.2
        · exact .inl (Prod.ext (p₁.1.trans p₃.1.symm) (Prod.ext (i.1.trans i.2.symm) eq))
        · exact .inr (Prod.ext (p₁.1.symm.trans p₂.1) (Prod.ext (ha.trans hb.symm) (by omega)))
      · exact .inl (inner_unique xb.symm yb.symm hb i.1 i.2)
    · exact .inl (inner_unique xa.symm ya.symm ha i.1 i.2)
  by_cases j : a.2.1 = 0 ∧ b.2.1 = 0
  · by_cases hx : x.2.1 = 0
    · exact .inr (inner_unique ya yb (fun hy => i ⟨hx, hy⟩) j.1 j.2)
    · exact .inr (inner_unique xa xb hx j.1 j.2)
  have mixed {u v s t : Point} (us : Near p u s) (ut : Near p u t) (vs : Near p v s)
      (hu : u.2.1 = 0) (hv : v.2.1 ≠ 0) (hs : s.2.1 = 0) (ht : t.2.1 ≠ 0) : False := by
    have h₁ := near_even ut hu ht
    have h₂ := near_even vs.symm hs hv
    have h₃ := (near_path us hu hs).2
    omega
  exfalso
  by_cases hx : x.2.1 = 0 <;> by_cases ha : a.2.1 = 0
  · exact mixed xa xb ya hx (by tauto) ha (by tauto)
  · exact mixed xb xa yb hx (by tauto) (by tauto) ha
  · exact mixed ya yb xa (by tauto) hx ha (by tauto)
  · exact mixed yb ya xb (by tauto) hx (by tauto) ha

/-- Distinct ports and three-edge links give a simple subcubic root without short cycles
of length three or four on valid input. -/
theorem sparse_root (p : Input) (hp : Valid p) : Sparse (root p) := by
  refine ⟨root_nodup hp, ?_, ?_, fun _ _ _ h k l => no_triangle hp (near_of_joined h)
    (near_of_joined k) (near_of_joined l), fun _ _ _ _ h k l m =>
    no_square hp (near_of_joined h) (near_of_joined k) (near_of_joined l) (near_of_joined m)⟩
  · intro x y h k
    have a := step_of_mem h
    have b := step_of_mem k
    simp only [Step, pathPt, linkPt, Prod.ext_iff] at a b
    grind
  · intro x a b c d ha hb hc hd hn
    have near (y) (hy : Joined (root p) x y) : y.2.1 = 0 →
        y = pathPt x.1 (x.2.2 + 1) ∨ y = pathPt x.1 (x.2.2 - 1) ∨ x.2.1 ≠ 0 := by
      have h := near_of_joined hy
      simp only [Near, Step, pathPt, linkPt, Prod.ext_iff] at h ⊢
      grind
    have uniq (y z) (hy : Joined (root p) x y) (hz : Joined (root p) x z) (hne : y ≠ z) :
        (y.2.1 = 0 ∨ z.2.1 = 0) ∧ (y.2.1 = 0 → z.2.1 = 0 → x.2.1 = 0) := by
      have h := near_of_joined hy
      have k := near_of_joined hz
      exact ⟨or_iff_not_imp_left.mpr fun ny => by_contra fun nz => hne (unique_link hp h k ny nz),
        fun ey ez => by_contra fun nx => hne (inner_unique h k nx ey ez)⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, List.nodup_nil, and_true] at hn
    have na := near _ ha
    have nb := near _ hb
    have nc := near _ hc
    have nd := near _ hd
    have ab := uniq _ _ ha hb hn.1.1
    have ac := uniq _ _ ha hc hn.1.2.1
    have ad := uniq _ _ ha hd hn.1.2.2
    have bc := uniq _ _ hb hc hn.2.1.1
    have bd := uniq _ _ hb hd hn.2.1.2
    have cd := uniq _ _ hc hd hn.2.2
    clear near uniq ha hb hc hd
    grind

open Finset

private def Small (p : Input) : Prop :=
  ∃ t : Finset Track, t.card ≤ 2 * p.1.length ∧ ∀ e ∈ conflicts p, e.1 ∈ t ∨ e.2 ∈ t

private theorem same_vertex {p : Input} {v : ℕ} (hv : v ∈ p.1) {a b : ℕ}
    (ha : a < 3) (hb : b < 3) (hne : a ≠ b) :
    ((v, a), (v, b)) ∈ conflicts p ∨ ((v, b), (v, a)) ∈ conflicts p := by
  have mem {x y : ℕ} (h : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0)) :
      ((v, x), (v, y)) ∈ conflicts p := by
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨v, hv, by simpa using h⟩
  by_cases h : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0)
  · exact .inl (mem h)
  · exact .inr (mem (by omega))

private theorem paint_of_small {p : Input} (hp : Valid p) (hs : Small p) : Paintable p := by
  obtain ⟨t, ht, he⟩ := hs
  let s := (tracks p).toFinset \ t
  have htcard : (tracks p).toFinset.card = 3 * p.1.length := by
    rw [List.toFinset_card_of_nodup (tracks_nodup hp)]
    simp [tracks, List.length_product, Nat.mul_comm]
  have lower : p.1.length ≤ s.card := by
    have h : (tracks p).toFinset ⊆ s ∪ t := by
      intro x hx
      simp [s, hx]
    have := (card_le_card h).trans (card_union_le s t)
    omega
  have spec (x : Track) (hx : x ∈ s) : x.1 ∈ p.1 ∧ x.2 < 3 ∧ x ∉ t := by
    rcases x with ⟨v, i⟩
    simp only [s, mem_sdiff, List.mem_toFinset, tracks, List.mem_product, List.mem_range] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  have inj : Set.InjOn Prod.fst (s : Set Track) := by
    rintro ⟨u, a⟩ ha ⟨v, b⟩ hb (h : u = v)
    subst v
    obtain ⟨hu, la, na⟩ := spec _ ha
    obtain ⟨_, lb, nb⟩ := spec _ hb
    by_contra hne
    have h : a ≠ b := fun h => hne (by rw [h])
    rcases same_vertex hu la lb h with h | h
    · exact (he _ h).elim na nb
    · exact (he _ h).elim nb na
  have all : s.image Prod.fst = p.1.toFinset := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      exact List.mem_toFinset.mpr (spec _ hx).1
    · rw [card_image_of_injOn inj]
      have hn : p.1.Nodup := hp.1.symm ▸ List.nodup_range
      rwa [List.toFinset_card_of_nodup hn]
  have ex (v : ℕ) : ∃ c : Fin 3, v ∈ p.1 → (v, c.val) ∉ t := by
    by_cases hv : v ∈ p.1
    · have hm := List.mem_toFinset.mpr hv
      rw [← all] at hm
      obtain ⟨⟨w, a⟩, ha, rfl⟩ := mem_image.mp hm
      exact ⟨⟨a, (spec _ ha).2.1⟩, fun _ => (spec _ ha).2.2⟩
    · exact ⟨0, fun h => (hv h).elim⟩
  choose f hf using ex
  refine ⟨f, fun e h eq => ?_⟩
  obtain ⟨ha, hb, _⟩ := hp.2.2 _ h
  have bad : ((e.1, (f e.1).val), (e.2, (f e.2).val)) ∈ conflicts p := by
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨e, h, ?_⟩
    rw [eq]
    simp
    omega
  exact (he _ bad).elim (hf _ ha) (hf _ hb)

private theorem small_of_paint {p : Input} (hp : Valid p) (hf : Paintable p) : Small p := by
  obtain ⟨f, hf⟩ := hf
  let s := p.1.toFinset.image (fun v => (v, (f v).val))
  have mem (x : Track) : x ∈ s ↔ x.1 ∈ p.1 ∧ x.2 = (f x.1).val := by
    rcases x with ⟨v, i⟩
    simp [s, eq_comm]
  have sub : s ⊆ (tracks p).toFinset := by
    rintro ⟨v, i⟩ hx
    obtain ⟨h, eq⟩ := (mem _).mp hx
    dsimp at h eq
    exact List.mem_toFinset.mpr (List.mem_product.mpr
      ⟨h, List.mem_range.mpr (eq.symm ▸ (f v).isLt)⟩)
  refine ⟨(tracks p).toFinset \ s, ?_, ?_⟩
  · have hn : p.1.Nodup := hp.1.symm ▸ List.nodup_range
    have sz : s.card = p.1.length := by
      unfold s
      rw [card_image_of_injective _ (by intro i j h; exact (Prod.mk.inj h).1),
        List.toFinset_card_of_nodup hn]
    rw [card_sdiff_of_subset sub, List.toFinset_card_of_nodup (tracks_nodup hp), sz]
    simp [tracks, List.length_product]
    omega
  intro e he
  obtain ⟨a, b, _⟩ := conflict_spec hp he
  simp only [mem_sdiff, List.mem_toFinset, a, b, true_and, mem]
  simp only [conflicts, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with ⟨v, _, h⟩ | ⟨uv, huv, h⟩
  · rcases h with rfl | rfl | rfl <;> simp <;> omega
  · have hne : (f uv.1).val ≠ (f uv.2).val := mt Fin.ext (hf uv huv)
    rcases h with rfl | rfl | rfl <;> simp <;> omega

private theorem mem_ends {p : Input} {i : ℕ} (hi : i < (conflicts p).length) :
    (ends p i, i) ∈ (conflicts p).zipIdx := by
  have hj : i < (conflicts p).zipIdx.length := by simpa using hi
  simpa [List.getElem_zipIdx, ends, hi] using List.getElem_mem hj

private theorem path_mem {p : Input} {x : Track} (hx : x ∈ tracks p) {i : ℕ}
    (hi : i < (conflicts p).length + (conflicts p).length) :
    (pathPt x i, pathPt x (i + 1)) ∈ root p :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, hx,
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩)

private theorem links_mem {p : Input} {i : ℕ} (hi : i < (conflicts p).length) :
    (pathPt (ends p i).1 (2 * i), linkPt i 0) ∈ root p ∧
    (linkPt i 0, linkPt i 1) ∈ root p ∧
    (linkPt i 1, pathPt (ends p i).2 (2 * i)) ∈ root p := by
  refine ⟨?_, ?_, ?_⟩ <;> apply List.mem_append_right <;>
    exact List.mem_flatMap.mpr ⟨_, mem_ends hi, by simp⟩

private def Paid (s : Finset Point) (x : Track) : Prop := ∃ i, pathPt x (2 * i) ∈ s

-- A covered even position permits a matching leaving just that position unused:
-- pair to the left before the gap and to the right after it.
private theorem path_cost {p : Input} {s : Finset Point} (hs : ∀ e ∈ root p, e.1 ∈ s ∨ e.2 ∈ s)
    (x : Track) (hx : x ∈ tracks p) (j : ℕ) :
    (conflicts p).length ≤
      (((s.filter fun v => v.2.1 = 0).filter fun v => v.1 = x).erase (pathPt x (2 * j))).card := by
  let start (i : ℕ) := if i < j then 2 * i else 2 * i + 1
  let idx (i : ℕ) := if pathPt x (start i) ∈ s then start i else start i + 1
  have bounds (i : ℕ) : start i ≤ idx i ∧ idx i ≤ start i + 1 := by
    unfold idx
    split <;> omega
  rw [← card_range (conflicts p).length]
  apply card_le_card_of_injOn (fun i => pathPt x (idx i))
  · intro i hi
    have hi' := mem_range.mp hi
    have h := hs _ (path_mem hx (i := start i) (by unfold start; split <;> omega))
    have hne : idx i ≠ 2 * j := by
      have := bounds i
      unfold start at this
      split at this <;> omega
    have hm : pathPt x (idx i) ∈ s := by
      unfold idx
      split
      · assumption
      · exact h.resolve_left (by assumption)
    exact mem_erase.mpr ⟨by simpa [pathPt] using hne,
      mem_filter.mpr ⟨mem_filter.mpr ⟨hm, rfl⟩, rfl⟩⟩
  · intro i _ k _ eq
    have he : idx i = idx k := congrArg (fun v : Point => v.2.2) eq
    have h₁ := bounds i
    have h₂ := bounds k
    unfold start at h₁ h₂
    split at h₁ <;> split at h₂ <;> omega

private theorem small_of_covered {p : Input} (hp : Valid p) (hs : Covered (root p) (budget p)) :
    Small p := by
  classical
  obtain ⟨s, hsize, hs⟩ := hs
  let ts := (tracks p).toFinset
  let m := (conflicts p).length
  let t := ts.filter (Paid s)
  let missing (i : ℕ) := (ends p i).1 ∉ t ∧ (ends p i).2 ∉ t
  let b := (range m).filter missing
  let paths := s.filter fun v => v.2.1 = 0
  let links := s.filter fun v => ¬ v.2.1 = 0
  have path_bound : (tracks p).length * m + t.card ≤ paths.card := by
    have h (x) (hx : x ∈ ts) :
        m + (if Paid s x then 1 else 0) ≤ (paths.filter fun v => v.1 = x).card := by
      have hx' := List.mem_toFinset.mp hx
      split
      case isTrue h =>
        obtain ⟨j, hj⟩ := h
        have he : pathPt x (2 * j) ∈ paths.filter fun v => v.1 = x :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨hj, rfl⟩, rfl⟩
        have hcost := path_cost hs x hx' j
        change m ≤ ((paths.filter fun v => v.1 = x).erase (pathPt x (2 * j))).card at hcost
        exact (Nat.add_le_add_right hcost 1).trans_eq (card_erase_add_one he)
      case isFalse =>
        exact (path_cost hs x hx' 0).trans (card_le_card (erase_subset _ _))
    have hle := sum_le_sum h
    rw [sum_add_distrib, sum_const, smul_eq_mul, sum_boole, Nat.cast_id,
      sum_card_fiberwise_eq_card_filter paths ts Prod.fst] at hle
    have eq : ts.card = (tracks p).length := List.toFinset_card_of_nodup (tracks_nodup hp)
    rw [eq] at hle
    exact hle.trans (card_filter_le _ _)
  have link_bound : m + b.card ≤ links.card := by
    have h (i) (hi : i ∈ range m) :
        1 + (if missing i then 1 else 0) ≤ (links.filter fun v => v.2.2 = i).card := by
      have hi' : i < (conflicts p).length := mem_range.mp hi
      obtain ⟨ha, hb, hc⟩ := links_mem hi'
      have mem (j : ℕ) (h : linkPt i j ∈ s) : linkPt i j ∈ links.filter fun v => v.2.2 = i :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨h, Nat.succ_ne_zero _⟩, rfl⟩
      split
      case isFalse =>
        apply one_le_card.mpr
        exact (hs _ hb).elim (fun e => ⟨_, mem 0 e⟩) (fun e => ⟨_, mem 1 e⟩)
      case isTrue bad =>
        have hem : ends p i ∈ conflicts p := by
          simp [ends, hi']
        obtain ⟨hu, hv, _⟩ := conflict_spec hp hem
        have h₁ := (hs _ ha).resolve_left fun e => bad.1
          (mem_filter.mpr ⟨List.mem_toFinset.mpr hu, i, e⟩)
        have h₂ := (hs _ hc).resolve_right fun e => bad.2
          (mem_filter.mpr ⟨List.mem_toFinset.mpr hv, i, e⟩)
        exact one_lt_card_iff.mpr ⟨_, _, mem 0 h₁, mem 1 h₂, by simp [linkPt]⟩
    have hle := sum_le_sum h
    rw [sum_add_distrib, sum_const, smul_eq_mul, card_range, mul_one, sum_boole, Nat.cast_id,
      sum_card_fiberwise_eq_card_filter links (range m) (fun v => v.2.2)] at hle
    exact hle.trans (card_filter_le _ _)
  refine ⟨t ∪ b.image (fun i => (ends p i).1), ?_, ?_⟩
  · have sum : paths.card + links.card = s.card := card_filter_add_card_filter_not _
    change s.card ≤ (tracks p).length * m + m + 2 * p.1.length at hsize
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add_left card_image_le _).trans
    omega
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have ee : (conflicts p)[i] = ends p i := by simp [ends, hi]
  rw [ee]
  by_cases h : missing i
  · exact .inl (mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hi, h⟩)))
  · unfold missing at h
    simp only [mem_union]
    tauto

private theorem covered_of_small {p : Input} (hp : Valid p) (hst : Small p) :
    Covered (root p) (budget p) := by
  obtain ⟨t, ht, conflict⟩ := hst
  let ts := (tracks p).toFinset
  let m := (conflicts p).length
  let pick (z : Track × ℕ) := pathPt z.1 (if z.1 ∈ t then 2 * z.2 else 2 * z.2 + 1)
  let core := (ts ×ˢ range m).image pick
  let last := t.image fun x => pathPt x (2 * m)
  let links := (range m).image fun i => linkPt i (if (ends p i).1 ∈ t then 1 else 0)
  let s := core ∪ last ∪ links
  have even (x : Track) (hx : x ∈ tracks p) (htx : x ∈ t) (i : ℕ) (hi : i ≤ m) :
      pathPt x (2 * i) ∈ s := by
    apply mem_union_left
    rcases hi.eq_or_lt with eq | lt
    · subst i
      exact mem_union_right _ (mem_image_of_mem _ htx)
    · apply mem_union_left
      exact mem_image.mpr ⟨(x, i), mem_product.mpr ⟨List.mem_toFinset.mpr hx, mem_range.mpr lt⟩,
        by simp [pick, htx]⟩
  have odd (x : Track) (hx : x ∈ tracks p) (htx : x ∉ t) (i : ℕ) (hi : i < m) :
      pathPt x (2 * i + 1) ∈ s := by
    apply mem_union_left
    apply mem_union_left
    exact mem_image.mpr ⟨(x, i), mem_product.mpr ⟨List.mem_toFinset.mpr hx, mem_range.mpr hi⟩,
      by simp [pick, htx]⟩
  refine ⟨s, ?_, ?_⟩
  · have lower : core.card ≤ (tracks p).length * m := by
      apply card_image_le.trans
      rw [card_product, card_range, show ts.card = (tracks p).length from
        List.toFinset_card_of_nodup (tracks_nodup hp)]
    have upper : links.card ≤ m := card_image_le.trans (by simp)
    have last_le : last.card ≤ t.card := card_image_le
    have := card_union_le core last
    apply (card_union_le _ _).trans
    change (core ∪ last).card + links.card ≤ (tracks p).length * m + m + 2 * p.1.length
    omega
  intro e he
  simp only [root, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with ⟨x, hx, j, hj, rfl⟩ | ⟨⟨uv, i⟩, huv, he⟩
  · have hj' : j < m + m := List.mem_range.mp hj
    dsimp only
    by_cases htx : x ∈ t
    · by_cases h : j % 2 = 0
      · left
        convert even x hx htx (j / 2) (by omega) using 2
        omega
      · right
        convert even x hx htx (j / 2 + 1) (by omega) using 2
        omega
    · by_cases h : j % 2 = 0
      · right
        convert odd x hx htx (j / 2) (by omega) using 2
        omega
      · left
        convert odd x hx htx (j / 2) (by omega) using 2
        omega
  · have hi : i < (conflicts p).length := by simpa using (List.mem_zipIdx huv).2.1
    have eq : uv = ends p i := by simpa [ends, hi] using (List.mem_zipIdx huv).2.2
    have hu : uv ∈ conflicts p := by simp [eq, ends, hi]
    obtain ⟨hx, hy, _⟩ := conflict_spec hp hu
    have link : linkPt i (if uv.1 ∈ t then 1 else 0) ∈ s := by
      rw [eq]
      exact mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi))
    by_cases h : uv.1 ∈ t
    · simp only [h, ↓reduceIte] at link
      have edge := even uv.1 hx h i hi.le
      rcases he with rfl | rfl | rfl <;>
        first | exact Or.inl edge | exact Or.inr link | exact Or.inl link
    · simp only [h, ↓reduceIte] at link
      have edge := even uv.2 hy ((conflict uv hu).resolve_left h) i hi.le
      rcases he with rfl | rfl | rfl <;>
        first | exact Or.inr link | exact Or.inl link | exact Or.inr edge

/-- A valid input admits a three-coloring exactly when its root meets the cover budget. -/
theorem covered_root (p : Input) (hp : Valid p) : Covered (root p) (budget p) ↔ Paintable p :=
  ⟨fun hs => paint_of_small hp (small_of_covered hp hs),
    fun hf => covered_of_small hp (small_of_paint hp hf)⟩

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs.Cover
