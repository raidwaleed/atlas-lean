/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import Mathlib.Data.Finset.Max
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three ranks for planar graphs

A finite simple graph is straight-line planar exactly when it has three natural-valued ranks
below its vertex count such that each vertex outranks every other vertex and both endpoints
of every nonincident edge in some coordinate. The coordinate may depend on the comparison.
The implication from ranks to planarity needs neither finiteness nor a bound on the ranks.
-/

open SimpleGraph

/-! ### Comparing directed edges by vertical rays -/

namespace MetaMathlibExt.FiveColor.Drawing

variable {V : Type*} {G : SimpleGraph V} (D : Drawing G)

/-- **Signed vertical ray index.** At vertex `c`, the oriented segment from `a` to `b`
contributes zero outside its half-open horizontal span (left endpoint included). Inside, it
contributes one if directed rightward and strictly above `c`, or leftward and not strictly
above `c`, and minus one otherwise. -/
private noncomputable def rayIndex (a b c : V) : ℤ :=
  2 * rayEdge D a b (D.x c) (D.y c) - (tick (D.x a ≤ D.x c) - tick (D.x b ≤ D.x c))

/-- Reversing a segment between distinct vertices negates its signed vertical ray index. -/
private lemma rayIndex_rev {a b : V} (h : a ≠ b) (c : V) :
    D.rayIndex b a c = -D.rayIndex a b c := by
  rw [rayIndex, rayIndex, rayEdge_rev D h]; ring

private lemma cut_eq {a c d : V} (hcd : G.Adj c d) (h : D.x c < D.x d)
    (hac : a ≠ c) (had : a ≠ d) {b : V} (hab : G.Adj a b) :
    cut D c d (D.x c) (D.x d) a =
      tick (D.x c ≤ D.x a) - tick (D.x d ≤ D.x a) - rayEdge D c d (D.x a) (D.y a) := by
  rcases lt_or_gt_of_ne (D.xinj.ne hac) with h₁ | h₁
  · simp [cut, rayEdge, tick, h₁.not_ge, h₁.not_gt, (h₁.trans h).not_ge]
  rcases lt_or_gt_of_ne (D.xinj.ne had) with h₂ | h₂
  · have hn : D.height c d (D.x a) ≠ D.y a := by
      intro he
      have hne : ({a, b} : Set V) ≠ {c, d} := by
        intro heq
        have : a ∈ ({c, d} : Set V) := heq ▸ Set.mem_insert a _
        simp [hac, had] at this
      obtain ⟨w, -, hw, hwx⟩ := D.contact_at_vertex hab hcd hne
        (show D.point a ∈ Segment (D.point a) (D.point b) from ⟨0, by simp⟩)
        (by simpa only [he] using D.height_mem_segment h h₁.le h₂.le)
      obtain rfl := D.xinj hwx
      exact hw.elim hac had
    rcases hn.lt_or_gt with ht | ht <;>
      simp [cut, rayEdge, tick, h₁, h₁.le, h₂.le, h₂.not_ge, ht, ht.not_gt]
  · simp [cut, rayEdge, tick, h₁.le, h₂.le, h₂.not_ge]

-- On disjoint edges the differences of ray counts are symmetric.
private lemma rayIndex_diff_aux {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (h : D.x c < D.x d) :
    D.rayIndex a b d - D.rayIndex a b c = D.rayIndex c d b - D.rayIndex c d a := by
  have he := edge_diff D (p := c) (q := d) hab.ne h.le (by
    intro z hs ht hz heq
    have hne : ({a, b} : Set V) ≠ {c, d} := by
      intro hh
      have : a ∈ ({c, d} : Set V) := hh ▸ Set.mem_insert a _
      simp [hac, had] at this
    obtain ⟨w, hw, hw', -⟩ := shared_of_equal D hab hcd hne hz
      ⟨(min_le_left ..).trans hs, ht.trans (le_max_right ..)⟩ heq.symm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hw'
    rcases hw with rfl | rfl
    · exact hw'.elim hac had
    · exact hw'.elim hbc hbd)
  rw [D.height_left, D.height_right hcd.ne, cut_eq D hcd h hac had hab,
    cut_eq D hcd h hbc hbd hab.symm] at he
  have flip {i j : V} (hn : i ≠ j) : tick (D.x i ≤ D.x j) = 1 - tick (D.x j ≤ D.x i) := by
    rcases (D.xinj.ne hn).lt_or_gt with ht | ht <;> simp [tick, ht.le, ht.not_ge]
  unfold rayIndex
  rw [flip hac, flip had, flip hbc, flip hbd]
  omega

/-- For two edges without a common endpoint, the change in the signed vertical ray index
of either edge along the other is the same. -/
private lemma rayIndex_diff {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    D.rayIndex a b d - D.rayIndex a b c = D.rayIndex c d b - D.rayIndex c d a := by
  rcases (D.xinj.ne hcd.ne).lt_or_gt with h | h
  · exact rayIndex_diff_aux D hab hcd hac had hbc hbd h
  · have he := rayIndex_diff_aux D hab hcd.symm had hac hbd hbc h
    rw [rayIndex_rev D hcd.ne, rayIndex_rev D hcd.ne] at he
    omega

private noncomputable def turn (v a b : V) : ℤ :=
  D.rayIndex v a b - D.rayIndex v a v - (D.rayIndex v b a - D.rayIndex v b v)

-- Order the leftward spokes by increasing slope, then the rightward spokes likewise.
private noncomputable def dir (v a : V) : ℕ ×ₗ ℝ :=
  toLex (if D.x a < D.x v then 0 else 1, D.slope v a)

private lemma turn_aux {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b)
    (h : D.x a < D.x b) :
    (dir D v a < dir D v b ∧ turn D v a b = -1) ∨
    (dir D v b < dir D v a ∧ turn D v a b = 1) := by
  have neq := ne_of_apply_ne D.x h.ne
  rcases (D.xinj.ne ha.ne).lt_or_gt with h₁ | h₁
  · have h₂ := h₁.trans h
    have he : D.y a < D.height v b (D.x a) ↔ D.slope v a < D.slope v b := by
      simpa only [D.height_right ha.ne] using D.height_lt_iff_slope (a := v) (b := a) (c := b) h₁
    rcases (D.slope_ne ha hb h₁ h₂ neq).lt_or_gt with ht | ht <;>
      simp [dir, Prod.Lex.toLex_lt_toLex, turn, rayIndex, rayEdge, tick, h.le, h.not_ge,
        h₁.le, h₁.not_gt, h₁.not_ge, h₂.le, h₂.not_gt, h₂.not_ge, he, ht, ht.not_gt]
  rcases (D.xinj.ne hb.ne).lt_or_gt with h₂ | h₂
  · simp [dir, Prod.Lex.toLex_lt_toLex, turn, rayIndex, rayEdge, tick, h.le, h.not_ge,
      h₁, h₁.le, h₁.not_ge, h₂.le, h₂.not_gt, h₂.not_ge]
  · have he : D.y b < D.height v a (D.x b) ↔ D.slope v a < D.slope v b := by
      conv => lhs; lhs; rw [← D.height_right hb.ne]
      simp only [Drawing.height, add_lt_add_iff_left]
      rw [← neg_lt_neg_iff, ← neg_mul, ← neg_mul,
        mul_lt_mul_iff_right₀ (neg_pos.mpr (sub_neg.mpr h₂))]
    have hn : D.slope v a ≠ D.slope v b := by
      intro hs
      have ht : D.height v a (D.x b) = D.y b := by
        rw [← D.height_right hb.ne]; simp only [Drawing.height, hs]
      have hne : ({v, a} : Set V) ≠ {v, b} := by
        intro hh
        have : a ∈ ({v, b} : Set V) := hh ▸ Set.mem_insert_of_mem _ rfl
        simp [ha.ne', neq] at this
      obtain ⟨w, hw, -, hwx⟩ := shared_of_equal D ha hb hne
        ⟨(min_le_right ..).trans h.le, h₂.le.trans (le_max_left ..)⟩
        ⟨min_le_right .., le_max_right ..⟩ (ht.trans (D.height_right hb.ne).symm)
      obtain rfl := D.xinj hwx
      simp [hb.ne', neq.symm] at hw
    rcases hn.lt_or_gt with ht | ht <;>
      simp [dir, Prod.Lex.toLex_lt_toLex, turn, rayIndex, rayEdge, tick, h.le, h.not_ge,
        h₁, h₁.le, h₁.not_ge, h₂, h₂.le, h₂.not_ge, he, ht, ht.not_gt]

private lemma turn_order {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) (hne : a ≠ b) :
    (dir D v a < dir D v b ∧ turn D v a b = -1) ∨
    (dir D v b < dir D v a ∧ turn D v a b = 1) := by
  rcases (D.xinj.ne hne).lt_or_gt with h | h
  · exact turn_aux D ha hb h
  have he : turn D v a b = -turn D v b a := by unfold turn; omega
  rcases turn_aux D hb ha h with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · exact .inr ⟨ht, by omega⟩
  · exact .inl ⟨ht, by omega⟩

/-- A probe strictly to the left of both endpoints has zero ray index. -/
private lemma rayIndex_left {v a b : V} (ha : D.x v < D.x a) (hb : D.x v < D.x b) :
    D.rayIndex a b v = 0 := by
  simp [rayIndex, rayEdge, tick, ha.not_ge, hb.not_ge]

/-- For distinct rightward edges from `v`, comparing each edge at the opposite endpoint
gives ray indices differing by one. -/
private lemma rayIndex_right {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) (hne : a ≠ b)
    (h₁ : D.x v < D.x a) (h₂ : D.x v < D.x b) :
    D.rayIndex v a b - D.rayIndex v b a = -1 ∨ D.rayIndex v a b - D.rayIndex v b a = 1 := by
  have h := turn_order D ha hb hne
  have z {a} (hs : D.x v < D.x a) : D.rayIndex v a v = -1 := by
    simp [rayIndex, rayEdge, tick, hs.not_ge]
  unfold turn at h
  rw [z h₁, z h₂] at h
  omega

/-- At three distinct neighbours of `v`, the cyclic sum of differences between the ray
indices of successive spokes evaluated at each other's endpoints is one or minus one. -/
private lemma rayIndex_cyclic {v a b c : V} (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    let s := D.rayIndex v a b - D.rayIndex v b a + (D.rayIndex v b c - D.rayIndex v c b) +
      (D.rayIndex v c a - D.rayIndex v a c)
    s = -1 ∨ s = 1 := by
  have h₁ := turn_order D ha hb hab
  have h₂ := turn_order D hb hc hbc
  have h₃ := turn_order D hc ha hca
  unfold turn at h₁ h₂ h₃
  dsimp only
  rcases h₁ with ⟨h, h₁⟩ | ⟨h, h₁⟩ <;> rcases h₂ with ⟨k, h₂⟩ | ⟨k, h₂⟩ <;>
    rcases h₃ with ⟨l, h₃⟩ | ⟨l, h₃⟩ <;>
    first | omega | exact (lt_asymm (h.trans k) l).elim | exact (lt_asymm (k.trans h) l).elim

end MetaMathlibExt.FiveColor.Drawing

open Finset

namespace SimpleGraph.PlanarRanks

open MetaMathlibExt.FiveColor

variable {V : Type*} {G : SimpleGraph V}

/-! ### The ordered frontier -/

private def unitSign (i : ℤ) := i = -1 ∨ i = 1

private def cmp (P : V → V → ℤ) (a b : V) := P a b - P b a

private lemma cmp_rev (P : V → V → ℤ) (a b : V) : cmp P a b = -cmp P b a := by
  unfold cmp; omega

private noncomputable def fan (D : Drawing G) (P : V → V → ℤ) (v a b : V) :=
  P v b + D.rayIndex v a b

-- S is the remaining vertex set. P a is a sum of ray counts along an attachment to a ∈ B.
-- The last condition records that extending this attachment gives a cut in the order of spokes.
private structure Rim (D : Drawing G) (S B : Finset V) (P : V → V → ℤ) : Prop where
  sub : B ⊆ S
  pair : ∀ {a b}, a ∈ B → b ∈ B → a ≠ b → unitSign (cmp P a b)
  tri : ∀ {a b c}, a ∈ B → b ∈ B → c ∈ B → cmp P a b + cmp P b c + cmp P c a ≤ 1
  along : ∀ {a b c}, a ∈ B → b ∈ S → c ∈ S → G.Adj b c → a ≠ b → a ≠ c →
    P a c - P a b = D.rayIndex b c a
  spokes : ∀ {v a b}, v ∈ B → a ∈ S → b ∈ S → G.Adj v a → G.Adj v b → a ≠ b →
    unitSign (cmp (fan D P v) a b)

variable {D : Drawing G} {S B : Finset V} {P : V → V → ℤ}

private lemma Rim.start {v : V} (hv : v ∈ S) (hl : ∀ a ∈ S, D.x v ≤ D.x a) :
    Rim D S {v} (fun _ _ => 0) := by
  have lt {a} (ha : a ∈ S) (hne : v ≠ a) := lt_of_le_of_ne (hl a ha) (D.xinj.ne hne)
  constructor
  · simpa
  · simp
  · simp [cmp]
  · intro a b c ha hb hc _ h₁ h₂
    obtain rfl := mem_singleton.mp ha
    rw [D.rayIndex_left (lt hb h₁) (lt hc h₂), sub_zero]
  · intro w a b hw has hbs ha hb hne
    obtain rfl := mem_singleton.mp hw
    simpa only [unitSign, cmp, fan, zero_add] using
      D.rayIndex_right ha hb hne (lt has ha.ne) (lt hbs hb.ne)

private lemma Rim.advance [DecidableEq V] [DecidableRel G.Adj] (r : Rim D S B P)
    {v : V} (hv : v ∈ B) :
    Rim D (S.erase v) ((S.erase v).filter fun a => a ∈ B ∨ G.Adj v a)
      (fun a => if a ∈ B then P a else fan D P v a) := by
  let T := S.erase v
  let C := T.filter fun a => a ∈ B ∨ G.Adj v a
  let Q := fun a => if a ∈ B then P a else fan D P v a
  have spec {a} (ha : a ∈ C) : a ≠ v ∧ a ∈ S ∧ (a ∈ B ∨ G.Adj v a) := by
    simpa only [C, T, mem_filter, mem_erase, and_assoc] using ha
  have mix {a b} (ha : a ∈ B) (hav : a ≠ v) (hb : b ∈ C) (h : b ∉ B) :
      cmp Q a b = cmp P a v := by
    obtain ⟨-, hs, had⟩ := spec hb
    have he := r.along ha (r.sub hv) hs (had.resolve_left h) hav (by rintro rfl; contradiction)
    simp only [cmp, Q, ite_eq_left ha, ite_eq_right h, fan]
    omega
  have same {a b} (ha : a ∈ B) (hb : b ∈ B) : cmp Q a b = cmp P a b := by
    simp only [cmp, Q, ite_eq_left ha, ite_eq_left hb]
  have fresh {a b} (ha : a ∉ B) (hb : b ∉ B) : cmp Q a b = cmp (fan D P v) a b := by
    simp only [cmp, Q, ite_eq_right ha, ite_eq_right hb]
  change Rim D T C Q
  refine ⟨filter_subset .., ?_, ?_, ?_, ?_⟩
  · intro a b ha hb hne
    obtain ⟨hav, has, ha'⟩ := spec ha
    obtain ⟨hbv, hbs, hb'⟩ := spec hb
    by_cases h : a ∈ B <;> by_cases k : b ∈ B
    · rw [same h k]; exact r.pair h k hne
    · rw [mix h hav hb k]; exact r.pair h hv hav
    · rw [cmp_rev, mix k hbv ha h, ← cmp_rev]; exact r.pair hv k hbv.symm
    · rw [fresh h k]; exact r.spokes hv has hbs (ha'.resolve_left h) (hb'.resolve_left k) hne
  · intro a b c ha hb hc
    obtain ⟨hav, _, ha'⟩ := spec ha
    obtain ⟨hbv, _, hb'⟩ := spec hb
    obtain ⟨hcv, _, hc'⟩ := spec hc
    by_cases hab : a = b
    · subst b; unfold cmp; omega
    by_cases hbc : b = c
    · subst c; unfold cmp; omega
    by_cases hca : c = a
    · subst c; unfold cmp; omega
    have newPair {x y} (hx : x ∈ C) (hy : y ∈ C) (h : x ∉ B) (k : y ∉ B) (ne : x ≠ y) :
        cmp Q x y ≤ 1 := by
      rw [fresh h k]
      have := r.spokes hv (spec hx).2.1 (spec hy).2.1 ((spec hx).2.2.resolve_left h)
        ((spec hy).2.2.resolve_left k) ne
      unfold unitSign at this
      omega
    by_cases h : a ∈ B <;> by_cases k : b ∈ B <;> by_cases l : c ∈ B
    · rw [same h k, same k l, same l h]; exact r.tri h k l
    · rw [same h k, mix k hbv hc l, cmp_rev Q c, mix h hav hc l, ← cmp_rev]
      exact r.tri h k hv
    · rw [mix h hav hb k, cmp_rev Q b, mix l hcv hb k, ← cmp_rev, same l h]
      exact r.tri h hv l
    · rw [mix h hav hb k, cmp_rev Q c, mix h hav hc l]; have := newPair hb hc k l hbc; omega
    · rw [cmp_rev Q a, mix k hbv ha h, ← cmp_rev, same k l, mix l hcv ha h]
      exact r.tri hv k l
    · rw [cmp_rev Q a, mix k hbv ha h, mix k hbv hc l]; have := newPair hc ha l h hca; omega
    · rw [cmp_rev Q b, mix l hcv hb k, mix l hcv ha h]; have := newPair ha hb h k hab; omega
    · rw [fresh h k, fresh k l, fresh l h]
      have := D.rayIndex_cyclic (ha'.resolve_left h) (hb'.resolve_left k) (hc'.resolve_left l)
        hab hbc hca
      dsimp only at this
      unfold cmp fan
      omega
  · intro a b c ha hb hc he hab hac
    obtain ⟨hbv, hbs⟩ := mem_erase.mp hb
    obtain ⟨hcv, hcs⟩ := mem_erase.mp hc
    by_cases h : a ∈ B
    · simp only [Q, ite_eq_left h]; exact r.along h hbs hcs he hab hac
    have h₁ := r.along hv hbs hcs he hbv.symm hcv.symm
    have h₂ := D.rayIndex_diff ((spec ha).2.2.resolve_left h) he hbv.symm hcv.symm hab hac
    simp only [Q, ite_eq_right h, fan]
    omega
  · intro a b c ha hb hc he hf hne
    obtain ⟨hbv, hbs⟩ := mem_erase.mp hb
    obtain ⟨hcv, hcs⟩ := mem_erase.mp hc
    by_cases h : a ∈ B
    · simpa only [cmp, fan, Q, ite_eq_left h] using r.spokes h hbs hcs he hf hne
    obtain ⟨_, has, ha'⟩ := spec ha
    have h₁ := r.along hv has hbs he (spec ha).1.symm hbv.symm
    have h₂ := r.along hv has hcs hf (spec ha).1.symm hcv.symm
    have ht := D.rayIndex_cyclic he hf (ha'.resolve_left h).symm hne hcv hbv.symm
    dsimp only at ht
    simp only [D.rayIndex_rev (ha'.resolve_left h).ne] at ht
    simp only [cmp, Q, fan, ite_eq_right h]
    unfold unitSign
    omega

private def idx (B : Finset V) (P : V → V → ℤ) (a : V) :=
  (B.filter fun x => cmp P x a = 1).card

private lemma Rim.lt_iff (r : Rim D S B P) {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    idx B P a < idx B P b ↔ cmp P a b = 1 := by
  have step {u v} (hu : u ∈ B) (hv : v ∈ B) (h : cmp P u v = 1) :
      idx B P u < idx B P v := by
    apply card_lt_card
    refine ⟨?_, fun hsub => ?_⟩
    · intro w hw
      obtain ⟨hw, he⟩ := mem_filter.mp hw
      have := r.tri hw hu hv
      have hn : w ≠ v := by rintro rfl; unfold cmp at *; omega
      have hp := r.pair hw hv hn
      refine mem_filter.mpr ⟨hw, ?_⟩
      unfold unitSign cmp at hp
      unfold cmp at he h this ⊢
      omega
    · have := (mem_filter.mp (hsub (mem_filter.mpr ⟨hu, h⟩))).2
      simp [cmp] at this
  refine ⟨fun h => ?_, step ha hb⟩
  rcases r.pair ha hb (ne_of_apply_ne _ h.ne) with he | he
  · exact (lt_asymm h (step hb ha (by rw [cmp_rev, he]; decide))).elim
  · exact he

private lemma Rim.order_ne (r : Rim D S B P) {a b : V} (ha : a ∈ B) (hb : b ∈ B)
    (hn : a ≠ b) : idx B P a ≠ idx B P b := by
  rcases r.pair ha hb hn with h | h
  · exact ((r.lt_iff hb ha).mpr (by rw [cmp_rev, h]; decide)).ne'
  · exact ((r.lt_iff ha hb).mpr h).ne

private lemma Rim.no_cross (r : Rim D S B P) {a b c d : V}
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)
    (hab : idx B P a < idx B P b) (hbc : idx B P b < idx B P c)
    (hcd : idx B P c < idx B P d) (hac : G.Adj a c) (hbd : G.Adj b d) : False := by
  have ab := ne_of_apply_ne (idx B P) hab.ne
  have bc := ne_of_apply_ne (idx B P) hbc.ne
  have cd := ne_of_apply_ne (idx B P) hcd.ne
  have ad := ne_of_apply_ne (idx B P) ((hab.trans hbc).trans hcd).ne
  have h₁ := r.along ha (r.sub hb) (r.sub hd) hbd ab ad
  have h₂ := r.along hc (r.sub hb) (r.sub hd) hbd bc.symm cd
  have h₃ := r.along hb (r.sub ha) (r.sub hc) hac ab.symm bc
  have h₄ := r.along hd (r.sub ha) (r.sub hc) hac ad.symm cd.symm
  have h₅ := D.rayIndex_diff hac hbd ab ad bc.symm cd
  have h₆ := (r.lt_iff ha hd).mp ((hab.trans hbc).trans hcd)
  rw [r.lt_iff ha hb] at hab
  rw [r.lt_iff hb hc] at hbc
  rw [r.lt_iff hc hd] at hcd
  unfold cmp at hab hbc hcd h₆
  omega

-- Any vertex strictly inside a shortest chord is incident to no chord.
private lemma Rim.ear (r : Rim D S B P) (h : B.Nonempty) :
    ∃ v ∈ B, ∀ w ∈ B, G.Adj v w → ∀ u ∈ B,
      (idx B P u < idx B P v → idx B P u ≤ idx B P w) ∧
      (idx B P v < idx B P u → idx B P w ≤ idx B P u) := by
  classical
  let i := idx B P
  let C := (B ×ˢ B).filter fun p => G.Adj p.1 p.2 ∧ ∃ u ∈ B, i p.1 < i u ∧ i u < i p.2
  have chord {x y z} (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (he : G.Adj x z)
      (h₁ : i x < i y) (h₂ : i y < i z) : (x, z) ∈ C :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hx, hz⟩, he, y, hy, h₁, h₂⟩
  by_cases hn : C.Nonempty
  · obtain ⟨⟨a, b⟩, hp, hmin⟩ := exists_min_image C (fun p => i p.2 - i p.1) hn
    obtain ⟨hp, he, v, hv, h₁, h₂⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    change i a < i v at h₁
    change i v < i b at h₂
    refine ⟨v, hv, fun w hw e u hu => ⟨fun h₃ => le_of_not_gt fun h₄ => ?_,
      fun h₃ => le_of_not_gt fun h₄ => ?_⟩⟩
    · have hs : i v - i w ≥ i b - i a := hmin _ (chord hw hu hv e.symm h₄ h₃)
      have hwa : i w < i a := by omega
      exact r.no_cross hw ha hv hb hwa h₁ h₂ e.symm he
    · have hs : i w - i v ≥ i b - i a := hmin _ (chord hv hu hw e h₃ h₄)
      have hbw : i b < i w := by omega
      exact r.no_cross ha hv hb hw h₁ h₂ hbw he e
  · obtain ⟨v, hv⟩ := h
    exact ⟨v, hv, fun w hw e u hu => ⟨fun h₁ => le_of_not_gt fun h₂ =>
      hn ⟨_, chord hw hu hv e.symm h₂ h₁⟩, fun h₁ => le_of_not_gt fun h₂ =>
      hn ⟨_, chord hv hu hw e h₁ h₂⟩⟩⟩

section Construction

-- The first two ranks expose the rim: each other vertex exceeds an exposed vertex in
-- at least one of them. On the rim they increase and decrease, respectively.
private structure Layout (G : SimpleGraph V) (S B : Finset V) (P : V → V → ℤ)
    (x y z : V → ℕ) : Prop where
  bound : ∀ a ∈ S, x a < S.card ∧ y a < S.card ∧ z a < S.card
  outer : ∀ a ∈ B, ∀ b ∈ S, a ≠ b → x a < x b ∨ y a < y b
  order : ∀ a ∈ B, ∀ b ∈ B, cmp P a b = 1 → x a < x b ∧ y b < y a
  point : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → x a < x b ∨ y a < y b ∨ z a < z b
  edge : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∀ c ∈ S, c ≠ a → c ≠ b →
    (x a < x c ∧ x b < x c) ∨ (y a < y c ∧ y b < y c) ∨ (z a < z c ∧ z b < z c)

private def bump (m t : ℕ) := if t < m then t else t + 1

private lemma bump_mono (m : ℕ) {a b : ℕ} (h : a < b) : bump m a < bump m b := by
  unfold bump
  split_ifs <;> omega

private lemma bump_high {m t : ℕ} (h : m ≤ t) : m < bump m t := by
  simp [bump, h.not_gt]; omega

private lemma bump_low {m t : ℕ} (h : t < m) : bump m t < m := by
  simp [bump, h]

private lemma Layout.extend [DecidableEq V] [DecidableRel G.Adj]
    (r : Rim D S B P) {v : V} (hv : v ∈ B)
    (ear : ∀ w ∈ B, G.Adj v w → ∀ u ∈ B,
      (idx B P u < idx B P v → idx B P u ≤ idx B P w) ∧
      (idx B P v < idx B P u → idx B P w ≤ idx B P u))
    {x y z : V → ℕ}
    (l : Layout G (S.erase v) ((S.erase v).filter fun a => a ∈ B ∨ G.Adj v a)
      (fun a => if a ∈ B then P a else fan D P v a) x y z) :
    ∃ x y z, Layout G S B P x y z := by
  let T := S.erase v
  let C := T.filter fun a => a ∈ B ∨ G.Adj v a
  let Q := fun a => if a ∈ B then P a else fan D P v a
  change Layout G T C Q x y z at l
  have vs := r.sub hv
  have card : T.card + 1 = S.card := card_erase_add_one vs
  have old {a} (ha : a ∈ B) (hne : a ≠ v) : a ∈ C :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨hne, r.sub ha⟩, .inl ha⟩
  have ord {a b} (ha : a ∈ B) (hb : b ∈ B) (na : a ≠ v) (nb : b ≠ v)
      (hab : idx B P a < idx B P b) : x a < x b ∧ y b < y a := by
    apply l.order _ (old ha na) _ (old hb nb)
    simpa only [cmp, Q, ite_eq_left ha, ite_eq_left hb] using (r.lt_iff ha hb).mp hab
  let L := B.filter fun a => idx B P a < idx B P v
  let R := B.filter fun a => idx B P v < idx B P a
  let m := L.sup fun a => x a + 1
  let n := R.sup fun a => y a + 1
  have left {a} (ha : a ∈ L) : a ∈ B ∧ a ≠ v :=
    ⟨(mem_filter.mp ha).1, ne_of_apply_ne _ (mem_filter.mp ha).2.ne⟩
  have right {a} (ha : a ∈ R) : a ∈ B ∧ a ≠ v :=
    ⟨(mem_filter.mp ha).1, ne_of_apply_ne _ (mem_filter.mp ha).2.ne'⟩
  have lm {a} (ha : a ∈ L) : x a < m := le_sup (f := fun a => x a + 1) ha
  have rn {a} (ha : a ∈ R) : y a < n := le_sup (f := fun a => y a + 1) ha
  have cross {a b} (ha : a ∈ L) (hb : b ∈ R) : x a < x b ∧ y b < y a :=
    ord (left ha).1 (right hb).1 (left ha).2 (right hb).2
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2)
  have ly {a} (ha : a ∈ L) : n ≤ y a := Finset.sup_le fun _ hb => (cross ha hb).2
  have rx {b} (hb : b ∈ R) : m ≤ x b := Finset.sup_le fun _ ha => (cross ha hb).1
  have exposed {a} (ha : a ∈ T) : m ≤ x a ∨ n ≤ y a := by
    by_cases h : ∀ b ∈ L, x b < x a
    · exact .inl (Finset.sup_le h)
    push Not at h
    obtain ⟨b, hb, he⟩ := h
    right
    by_cases hba : b = a
    · exact hba ▸ ly hb
    exact (ly hb).trans ((l.outer b (old (left hb).1 (left hb).2) a ha hba).resolve_left
      he.not_gt).le
  have touch {w} (hw : w ∈ T) (he : G.Adj v w) : m ≤ x w + 1 ∧ n ≤ y w + 1 := by
    have hwc : w ∈ C := mem_filter.mpr ⟨hw, .inr he⟩
    have side {u} (hu : u ∈ B) (huv : u ≠ v) (hne : u ≠ w) :
        (idx B P u < idx B P v → x u < x w) ∧ (idx B P v < idx B P u → y u < y w) := by
      by_cases h : w ∈ B
      · have hn := r.order_ne hu h hne
        have hk := ear w h he u hu
        exact ⟨fun hh => (ord hu h huv he.ne' ((hk.1 hh).lt_of_ne hn)).1,
          fun hh => (ord h hu he.ne' huv ((hk.2 hh).lt_of_ne hn.symm)).2⟩
      have hc : cmp Q u w = cmp P u v := by
        have := r.along hu vs (mem_erase.mp hw).2 he huv hne
        simp only [cmp, Q, ite_eq_left hu, ite_eq_right h, fan]
        omega
      refine ⟨fun hh => (l.order u (old hu huv) w hwc (hc.trans ((r.lt_iff hu hv).mp hh))).1,
        fun hh => (l.order w hwc u (old hu huv) ?_).2⟩
      rw [cmp_rev, hc, ← cmp_rev]; exact (r.lt_iff hv hu).mp hh
    constructor
    · apply Finset.sup_le; intro u hu
      by_cases hn : u = w
      · exact hn ▸ le_rfl
      exact Nat.succ_le_succ (((side (left hu).1 (left hu).2 hn).1 (mem_filter.mp hu).2).le)
    · apply Finset.sup_le; intro u hu
      by_cases hn : u = w
      · exact hn ▸ le_rfl
      exact Nat.succ_le_succ (((side (right hu).1 (right hu).2 hn).2 (mem_filter.mp hu).2).le)
  let X a := if a = v then m else bump m (x a)
  let Y a := if a = v then n else bump n (y a)
  let Z a := if a = v then T.card else z a
  have eqs {a} (ha : a ∈ T) : X a = bump m (x a) ∧ Y a = bump n (y a) ∧ Z a = z a := by
    simp [X, Y, Z, (mem_erase.mp ha).1]
  have top {a} (ha : a ∈ T) : Z a < Z v := by
    simpa only [(eqs ha).2.2, Z, ite_true, ↓reduceIte, (mem_erase.mp ha).1] using
      (l.bound a ha).2.2
  have faces {a} (ha : a ∈ T) : X v < X a ∨ Y v < Y a := by
    simp only [X, Y, ↓reduceIte, (mem_erase.mp ha).1]
    exact (exposed ha).imp bump_high bump_high
  have place {a b} (ha : a ∈ B) (hb : b ∈ B) (h : cmp P a b = 1) :
      X a < X b ∧ Y b < Y a := by
    have hi := (r.lt_iff ha hb).mpr h
    have hn := ne_of_apply_ne _ hi.ne
    by_cases h₁ : a = v
    · subst a
      have hr : b ∈ R := mem_filter.mpr ⟨hb, hi⟩
      simp only [X, Y, hn.symm, ↓reduceIte]
      exact ⟨bump_high (rx hr), bump_low (rn hr)⟩
    by_cases h₂ : b = v
    · subst b
      have hl : a ∈ L := mem_filter.mpr ⟨ha, hi⟩
      simp only [X, Y, h₁, ↓reduceIte]
      exact ⟨bump_low (lm hl), bump_high (ly hl)⟩
    simp only [X, Y, h₁, h₂, ↓reduceIte]
    exact (ord ha hb h₁ h₂ hi).imp (bump_mono m) (bump_mono n)
  have newEdge {b c} (hb : b ∈ T) (he : G.Adj v b) (hc : c ∈ T) (hne : c ≠ b) :
      (X v < X c ∧ X b < X c) ∨ (Y v < Y c ∧ Y b < Y c) := by
    have ht := touch hb he
    have ho := l.outer b (mem_filter.mpr ⟨hb, .inr he⟩) c hc hne.symm
    simp only [X, Y, (mem_erase.mp hb).1, (mem_erase.mp hc).1, ↓reduceIte]
    exact ho.imp (fun h => ⟨bump_high (ht.1.trans h), bump_mono m h⟩)
      (fun h => ⟨bump_high (ht.2.trans h), bump_mono n h⟩)
  refine ⟨X, Y, Z, ?_, ?_, fun _ ha _ hb => place ha hb, ?_, ?_⟩
  · intro a ha
    by_cases h : a = v
    · subst a
      have hm : m ≤ T.card := Finset.sup_le fun a ha =>
        (l.bound a (mem_erase.mpr ⟨(left ha).2, r.sub (left ha).1⟩)).1
      have hn : n ≤ T.card := Finset.sup_le fun a ha =>
        (l.bound a (mem_erase.mpr ⟨(right ha).2, r.sub (right ha).1⟩)).2.1
      simp only [X, Y, Z, ↓reduceIte]; omega
    have ht : a ∈ T := mem_erase.mpr ⟨h, ha⟩
    have := l.bound a ht
    rw [(eqs ht).1, (eqs ht).2.1, (eqs ht).2.2]
    unfold bump; split_ifs <;> omega
  · intro a ha b hb hne
    by_cases h : a = v
    · subst a; exact faces (mem_erase.mpr ⟨hne.symm, hb⟩)
    by_cases k : b = v
    · subst b
      rcases r.pair ha hv hne with hh | hh
      · exact .inr (place hv ha (by rw [cmp_rev, hh]; decide)).2
      · exact .inl (place ha hv hh).1
    simp only [X, Y, h, k, ↓reduceIte]
    exact (l.outer a (old ha h) b (mem_erase.mpr ⟨k, hb⟩) hne).imp (bump_mono m) (bump_mono n)
  · intro a ha b hb hne
    by_cases h : a = v
    · subst a; exact (faces (mem_erase.mpr ⟨hne.symm, hb⟩)).imp_right Or.inl
    by_cases k : b = v
    · subst b; exact .inr (.inr (top (mem_erase.mpr ⟨h, ha⟩)))
    simp only [X, Y, Z, h, k, ↓reduceIte]
    exact (l.point a (mem_erase.mpr ⟨h, ha⟩) b (mem_erase.mpr ⟨k, hb⟩) hne).imp
      (bump_mono m) (Or.imp_left (bump_mono n))
  · intro a ha b hb e c hc hca hcb
    by_cases h : a = v
    · subst a
      exact (newEdge (mem_erase.mpr ⟨e.ne', hb⟩) e (mem_erase.mpr ⟨hca, hc⟩) hcb).imp_right Or.inl
    have ha' : a ∈ T := mem_erase.mpr ⟨h, ha⟩
    by_cases k : b = v
    · subst b
      exact (newEdge ha' e.symm (mem_erase.mpr ⟨hcb, hc⟩) hca).imp And.symm
        (fun t => Or.inl t.symm)
    have hb' : b ∈ T := mem_erase.mpr ⟨k, hb⟩
    by_cases j : c = v
    · subst c; exact .inr (.inr ⟨top ha', top hb'⟩)
    simp only [X, Y, Z, h, k, j, ↓reduceIte]
    exact (l.edge a ha' b hb' e c (mem_erase.mpr ⟨j, hc⟩) hca hcb).imp
      (And.imp (bump_mono m) (bump_mono m)) (Or.imp_left (And.imp (bump_mono n) (bump_mono n)))

end Construction

private lemma build (D : Drawing G) (S : Finset V) {B : Finset V} {P : V → V → ℤ}
    (r : Rim D S B P) : ∃ x y z, Layout G S B P x y z := by
  classical
  induction S using Finset.strongInductionOn generalizing B P with
  | _ S ih =>
    have step {C : Finset V} {Q} (h : Rim D S C Q) (hn : C.Nonempty) :
        ∃ x y z, Layout G S C Q x y z := by
      obtain ⟨v, hv, he⟩ := h.ear hn
      obtain ⟨x, y, z, hl⟩ := ih _ (erase_ssubset (h.sub hv)) (h.advance hv)
      exact hl.extend h hv he
    by_cases hn : B.Nonempty
    · exact step r hn
    rw [not_nonempty_iff_eq_empty.mp hn]
    rcases S.eq_empty_or_nonempty with he | hs
    · subst S
      exact ⟨0, 0, 0, by constructor <;> simp⟩
    obtain ⟨v, hv, hl⟩ := exists_min_image S D.x hs
    obtain ⟨x, y, z, l⟩ := step (Rim.start hv hl) (singleton_nonempty v)
    exact ⟨x, y, z, l.bound, by simp, by simp, l.point, l.edge⟩

/-- **Three separating ranks for planar graphs.** On a finite straight-line planar graph there
are three natural-valued functions, all values less than the vertex count, such that each vertex
outranks any other vertex in some coordinate and outranks both endpoints of any nonincident
edge in some coordinate. -/
public theorem exists_of_planar [Fintype V] (h : G.IsPlanar) :
    ∃ x y z : V → ℕ,
      (∀ a, x a < Fintype.card V ∧ y a < Fintype.card V ∧ z a < Fintype.card V) ∧
      (∀ a b, a ≠ b → x a < x b ∨ y a < y b ∨ z a < z b) ∧
      ∀ a b, G.Adj a b → ∀ c, c ≠ a → c ≠ b →
        (x a < x c ∧ x b < x c) ∨ (y a < y c ∧ y b < y c) ∨ (z a < z c ∧ z b < z c) := by
  cases isEmpty_or_nonempty V with
  | inl h₀ => exact ⟨0, 0, 0, by simp⟩
  | inr h₀ =>
    obtain ⟨D⟩ := drawing_of_planar h
    have r : Rim D univ ∅ 0 := by constructor <;> simp
    obtain ⟨x, y, z, l⟩ := build D univ r
    exact ⟨x, y, z, by simpa using l.bound, by simpa using l.point, by simpa using l.edge⟩

section Projection

private noncomputable def height (x : V → ℕ) (a : V) : ℝ := 3 ^ x a

private noncomputable def proj (x y z : V → ℕ) (a : V) : ℝ × ℝ :=
  (height x a - height z a, height y a - height z a)

private noncomputable def mix (x : V → ℕ) (a b : V) (t : ℝ) :=
  (1 - t) * height x a + t * height x b

private lemma separated {x : V → ℕ} {a b : V} (h : x a < x b) :
    2 * height x a < height x b := by
  have hp : (0 : ℝ) < 3 ^ x a := pow_pos (by norm_num) _
  have hq := pow_le_pow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) (show x a + 1 ≤ x b from h)
  rw [pow_succ] at hq
  unfold height; linarith

private lemma higher {x : V → ℕ} {a b c d : V} {t s : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : (s ≤ 1 - s ∧ x a < x c ∧ x b < x c) ∨ (1 - s ≤ s ∧ x a < x d ∧ x b < x d)) :
    mix x a b t < mix x c d s := by
  have bound {e} (ha : x a < x e) (hb : x b < x e) : 2 * mix x a b t < height x e := by
    unfold mix
    rcases le_total (height x a) (height x b) with hle | hle
    · linarith only [separated hb, mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hle)]
    · linarith only [separated ha, mul_nonneg ht (sub_nonneg.mpr hle)]
  have hp (e : V) : 0 ≤ height x e := pow_nonneg (by norm_num) _
  rcases h with ⟨h, ha, hb⟩ | ⟨h, ha, hb⟩
  · have he := bound ha hb
    unfold mix at he ⊢
    linarith only [he, mul_nonneg (sub_nonneg.mpr h) (hp c), mul_nonneg hs (hp d)]
  · have he := bound ha hb
    unfold mix at he ⊢
    linarith only [he, mul_nonneg (sub_nonneg.mpr h) (hp d), mul_nonneg (sub_nonneg.mpr hs') (hp c)]

variable {x y z : V → ℕ}

private def Beats (x y z : V → ℕ) (a b c : V) :=
  (x a < x c ∧ x b < x c) ∨ (y a < y c ∧ y b < y c) ∨ (z a < z c ∧ z b < z c)

-- The endpoint carrying at least half the weight wins in one of the lifted coordinates.
private lemma above {a b c d : V} (hc : Beats x y z a b c) (hd : Beats x y z a b d)
    {p : ℝ × ℝ} {t s : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h₁ : p.1 = mix x a b t - mix z a b t) (h₂ : p.2 = mix y a b t - mix z a b t)
    (h₃ : p.1 = mix x c d s - mix z c d s) (h₄ : p.2 = mix y c d s - mix z c d s) :
    mix z a b t < mix z c d s := by
  have hit : mix x a b t < mix x c d s ∨ mix y a b t < mix y c d s ∨
      mix z a b t < mix z c d s := by
    rcases le_total s (1 - s) with h | h
    · rcases hc with h' | h' | h'
      · exact .inl (higher ht ht' hs hs' (.inl ⟨h, h'⟩))
      · exact .inr (.inl (higher ht ht' hs hs' (.inl ⟨h, h'⟩)))
      · exact .inr (.inr (higher ht ht' hs hs' (.inl ⟨h, h'⟩)))
    · rcases hd with h' | h' | h'
      · exact .inl (higher ht ht' hs hs' (.inr ⟨h, h'⟩))
      · exact .inr (.inl (higher ht ht' hs hs' (.inr ⟨h, h'⟩)))
      · exact .inr (.inr (higher ht ht' hs hs' (.inr ⟨h, h'⟩)))
  rcases hit with h | h | h <;> linarith

private lemma split_seg {p : ℝ × ℝ} {a b : V}
    (h : p ∈ Segment (proj x y z a) (proj x y z b)) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      p.1 = mix x a b t - mix z a b t ∧ p.2 = mix y a b t - mix z a b t := by
  obtain ⟨t, ht, ht', hx, hy⟩ := h
  refine ⟨t, ht, ht', ?_, ?_⟩ <;> simp only [proj, mix] at * <;> linarith

private lemma disjoint_seg {a b c d : V} (hc : Beats x y z a b c) (hd : Beats x y z a b d)
    (ha : Beats x y z c d a) (hb : Beats x y z c d b) {p : ℝ × ℝ}
    (h : p ∈ Segment (proj x y z a) (proj x y z b))
    (k : p ∈ Segment (proj x y z c) (proj x y z d)) : False := by
  obtain ⟨_, ht, ht', hx, hy⟩ := split_seg h
  obtain ⟨_, hs, hs', hx', hy'⟩ := split_seg k
  exact lt_asymm (above hc hd ht ht' hs hs' hx hy hx' hy')
    (above ha hb hs hs' ht ht' hx' hy' hx hy)

private lemma shared {a b c p : ℝ × ℝ} (hb : b ∉ Segment a c) (hc : c ∉ Segment a b)
    (h : p ∈ Segment a b) (k : p ∈ Segment a c) : p = a := by
  obtain ⟨t, ht, -, hx, hy⟩ := h
  obtain ⟨s, hs, -, hu, hv⟩ := k
  rcases ht.eq_or_lt with he | ht
  · subst t; exact Prod.ext (by simpa using hx) (by simpa using hy)
  rcases le_total s t with hst | hst
  · exfalso
    apply hb
    refine ⟨s / t, div_nonneg hs ht.le, (div_le_one ht).mpr hst, ?_, ?_⟩ <;>
      rw [div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff ht.ne'] <;> linarith
  · have hsp := ht.trans_le hst
    exfalso
    apply hc
    refine ⟨t / s, div_nonneg ht.le hs, (div_le_one hsp).mpr hst, ?_, ?_⟩ <;>
      rw [div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff hsp.ne'] <;> linarith

/-- **Planarity from three separating ranks.** If each vertex outranks every other vertex
separately, and both endpoints of each nonincident edge simultaneously, in one of three natural
coordinates (which may depend on the comparison), the graph is straight-line planar. -/
public theorem planar_of_ranks
    (hp : ∀ a b, a ≠ b → x a < x b ∨ y a < y b ∨ z a < z b)
    (he : ∀ a b, G.Adj a b → ∀ c, c ≠ a → c ≠ b →
      (x a < x c ∧ x b < x c) ∨ (y a < y c ∧ y b < y c) ∨ (z a < z c ∧ z b < z c)) :
    G.IsPlanar := by
  let f := proj x y z
  have win {a b} (h : a ≠ b) : Beats x y z a a b := by simpa [Beats] using hp a b h
  have self (a : V) : f a ∈ Segment (f a) (f a) := ⟨0, by simp⟩
  have inj : Function.Injective f := by
    intro a b h
    by_contra hn
    exact disjoint_seg (win hn) (win hn) (win (Ne.symm hn)) (win (Ne.symm hn)) (self a)
      (show f a ∈ Segment (f b) (f b) by rw [h]; exact self b)
  have miss {a b c} (hab : G.Adj a b) (hca : c ≠ a) (hcb : c ≠ b) : f c ∉ Segment (f a) (f b) := by
    have ht := he a b hab c hca hcb
    exact fun h => disjoint_seg ht ht (win hca) (win hcb) h (self c)
  have one {a b c} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c) {p : ℝ × ℝ}
      (h : p ∈ Segment (f a) (f b)) (k : p ∈ Segment (f a) (f c)) : p = f a :=
    shared (miss hac hab.ne' hbc) (miss hab hac.ne' hbc.symm) h k
  refine .inr ⟨f, inj, fun _ _ h => inj.ne h.ne, ?_⟩
  intro a b c d hab hcd hne p h
  obtain ⟨h, k⟩ := h
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hac : a = c
  · subst c
    have hbd : b ≠ d := by rintro rfl; contradiction
    simp [one hab hcd hbd h k]
  by_cases had : a = d
  · subst d
    have hbc : b ≠ c := by rintro rfl; exact hne (Set.pair_comm ..)
    rw [segment_swap] at k
    simp [one hab hcd.symm hbc h k]
  by_cases hbc : b = c
  · subst c
    rw [segment_swap] at h
    simp [one hab.symm hcd had h k]
  by_cases hbd : b = d
  · subst d
    rw [segment_swap] at h k
    simp [one hab.symm hcd.symm hac h k]
  exact (disjoint_seg (he a b hab c (Ne.symm hac) (Ne.symm hbc))
    (he a b hab d (Ne.symm had) (Ne.symm hbd))
    (he c d hcd a hac had) (he c d hcd b hbc hbd) h k).elim

end Projection

end SimpleGraph.PlanarRanks
