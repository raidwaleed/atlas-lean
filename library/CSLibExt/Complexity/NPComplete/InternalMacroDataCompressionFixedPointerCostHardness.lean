/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MacroDataCompressionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Basic
import all CSLibExt.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.EdgeDominatingSetHardness
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup

/-!
# Hardness of internal macro compression at fixed pointer cost

Reduce EDGE DOMINATING SET to internal macro compression. The two endpoint words of an
edge overlap in one zero. A pointer can save at most one unit on an edge, and the source of
a saving must be on an edge with no saving. Thus the latter edges form a dominating set.

The problem and hardness result are credited to M. R. Garey and D. S. Johnson, *Computers
and Intractability: A Guide to the Theory of NP-Completeness* (1979), [SR23], p. 231
(references to Storer, 1977 and Storer and Szymanski, 1978), and J. A. Storer and
T. G. Szymanski, *Data compression via textual substitution*, JACM 29 (1982), 928–951,
doi:10.1145/322344.322346.
-/

namespace MetaMathlibExt.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost

open EdgeDominatingSet InternalMacroDataCompression

private abbrev Edge := ℕ × ℕ

private def runOf (h a : ℕ) := List.replicate (h - 1) (a + 1)

-- A row consists of the words of its two endpoints, sharing their middle zero.
private def endpoint (h a : ℕ) := (0 :: runOf h a) ++ [0]

private def row (h : ℕ) (e : Edge) := (0 :: runOf h e.1) ++ 0 :: (runOf h e.2 ++ [0])

private def tag (n : ℕ) (e : Edge) := n + 1 + n * e.1 + e.2

private def finish (n : ℕ) := n + 1 + n * n

-- The first letter is distinct from every separator. It keeps the budget positive
-- even for an empty graph with bound zero.
private def text (h n : ℕ) (E : List Edge) :=
  finish n :: E.flatMap (fun e => row h e ++ [tag n e])

private def target (h : ℕ) (i : EdgeDominatingSetInstance) :
    InternalMacroDataCompressionFixedPointerCostInstance :=
  (finish i.1 + 1, text h i.1 i.2.1, 1 + (2 * h + 1) * i.2.1.length + i.2.2)

private def hits (d e : Edge) := d.1 = e.1 ∨ d.1 = e.2 ∨ d.2 = e.1 ∨ d.2 = e.2

private theorem row_length {h : ℕ} (hh : 2 ≤ h) (e : Edge) :
    (row h e).length = 2 * h + 1 := by
  simp only [row, runOf, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]
  omega

private theorem row_letters {h : ℕ} {e : Edge} {a : ℕ} (ha : a ∈ row h e) :
    a = 0 ∨ a = e.1 + 1 ∨ a = e.2 + 1 := by
  simp only [row, runOf, List.mem_append, List.mem_cons, List.mem_replicate,
    List.not_mem_nil] at ha
  tauto

private theorem inside {l w r v : List ℕ} (he : l ++ w ++ r = v) (i : ℕ)
    (hl : l.length ≤ i) (hu : i < l.length + w.length) (hi : i < v.length) :
    v[i] ∈ w := by
  subst v
  rw [List.getElem_append_left (by simpa using hu), List.getElem_append_right hl]
  exact List.getElem_mem _

-- A factor of length > h meets an endpoint letter. If longer than h+1 it contains
-- both letters flanking the middle zero and determines the unordered pair.
private theorem common {h : ℕ} (hh : 2 ≤ h) {e d : Edge} (hne : e ≠ d)
    (hrev : (e.2, e.1) ≠ d) (hloop : e.1 ≠ e.2) {w : List ℕ}
    (he : w <:+: row h e) (hd : w <:+: row h d) (hl : h < w.length) :
    hits d e ∧ w.length = h + 1 := by
  obtain ⟨l, r, he⟩ := he
  have hlen := congrArg List.length he
  rw [List.length_append, List.length_append, row_length hh] at hlen
  have ha : l.length < h → d.1 = e.1 ∨ d.2 = e.1 := by
    intro hlt
    have hm := inside he ((h - 2) + 1) (by omega) (by omega) (by rw [row_length hh]; omega)
    simp only [row, runOf] at hm
    rw [List.getElem_append_left (by simp; omega), List.getElem_cons_succ,
      List.getElem_replicate] at hm
    have := row_letters (hd.subset hm)
    omega
  have hb : r.length < h → d.1 = e.2 ∨ d.2 = e.2 := by
    intro hlt
    have hm := inside he (h + 1) (by omega) (by omega) (by rw [row_length hh]; omega)
    simp only [row, runOf] at hm
    rw [List.getElem_append_right (by simp)] at hm
    have heq : h + 1 - (0 :: List.replicate (h - 1) (e.1 + 1)).length = 1 := by simp; omega
    simp only [heq, List.getElem_cons_succ] at hm
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hm
    have := row_letters (hd.subset hm)
    omega
  constructor
  · unfold hits
    omega
  · by_contra hc
    rcases ha (by omega) with h₁ | h₁ <;> rcases hb (by omega) with h₂ | h₂
    · omega
    · exact hne (Prod.ext h₁.symm h₂.symm)
    · exact hrev (Prod.ext h₂.symm h₁.symm)
    · omega

private def pack (n : ℕ) (E : List Edge) (F : Edge → Chunks) : Chunks :=
  [finish n] :: E.flatMap (fun e => F e ++ [[tag n e]])

/-! ### Unique separators cut every normal partition into rows. -/

private theorem tag_lt {n : ℕ} {e : Edge} (hu : e.1 < n) (hv : e.2 < n) :
    tag n e < finish n := by
  have h := Nat.mul_le_mul_left n hu
  rw [Nat.mul_succ] at h
  unfold tag finish
  omega

private theorem tag_inj {n : ℕ} {e d : Edge} (he : e.2 < n) (hd : d.2 < n)
    (ht : tag n e = tag n d) : e = d := by
  unfold tag at ht
  have hu : e.1 = d.1 := by
    rcases lt_trichotomy e.1 d.1 with h | h | h
    · have hm := Nat.mul_le_mul_left n h
      rw [Nat.mul_succ] at hm
      omega
    · exact h
    · have hm := Nat.mul_le_mul_left n h
      rw [Nat.mul_succ] at hm
      omega
  rw [hu] at ht
  exact Prod.ext hu (by omega)

private theorem row_le {e : Edge} {h n a : ℕ} (hu : e.1 < n) (hv : e.2 < n)
    (ha : a ∈ row h e) : a ≤ n := by
  have := row_letters ha
  omega

private theorem count_tag {n K a : ℕ} {E : List Edge} (hw : WellFormed (n, E, K))
    (ha : n < a) (h : ℕ) : (text h n E).count a ≤ 1 := by
  obtain ⟨hd, hb⟩ := hw
  have hnd : (finish n :: E.map (tag n)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, hd.map_on fun e he d hd =>
      tag_inj (hb e he).2.1 (hb d hd).2.1⟩
    rintro hm
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
    exact (tag_lt (hb e he).1 (hb e he).2.1).ne heq
  have hc : (E.flatMap fun e => row h e ++ [tag n e]).count a = (E.map (tag n)).count a := by
    clear hnd hd
    induction E with
    | nil => rfl
    | cons e E ih =>
      have hu := hb e (by simp)
      have hz : (row h e).count a = 0 :=
        List.count_eq_zero.mpr fun hm => ha.not_ge (row_le hu.1 hu.2.1 hm)
      have ht := ih fun d hd => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hb d (by simp [hd])
        exact ⟨h₁, h₂, h₃, fun h => h₄ (by simp [h])⟩
      rw [List.flatMap_cons, List.count_append, List.count_append, hz, ht, List.map_cons]
      simp [List.count_cons, Nat.add_comm]
  have heq : (text h n E).count a = (finish n :: E.map (tag n)).count a := by
    rw [text, List.count_cons, List.count_cons, hc]
  rw [heq]
  exact List.nodup_iff_count_le_one.mp hnd a

-- If a nonliteral chunk contains a letter, the source of that chunk gives a second copy.
private theorem unique_literal {D : Chunks} (hn : Normal D) {a : ℕ}
    (hc : D.flatten.count a ≤ 1) {w : List ℕ} (hw : w ∈ D) (ha : a ∈ w) : w = [a] := by
  rcases (hn w hw).2 with h | ⟨M, hm, hl, he⟩
  · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp h
    simp only [List.mem_singleton] at ha
    rw [ha]
  have hnot : w ∉ M := by
    intro hmem
    have := child_shorter (fun u hu => (hn u (hm.subset hu)).1) hl hmem
    rw [he] at this
    omega
  obtain ⟨l, r, rfl⟩ := hm
  simp only [List.flatten_append, List.count_append, he] at hc
  have hp := List.count_pos_iff.mpr ha
  simp only [List.mem_append, hnot, or_false] at hw
  rcases hw with hw | hw
  · have := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨w, hw, ha⟩)
    omega
  · have := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨w, hw, ha⟩)
    omega

private theorem cut {D : Chunks} {a : ℕ} {l r : List ℕ} (he : D.flatten = l ++ a :: r)
    (ha : a ∉ l) (hs : ∀ w ∈ D, a ∈ w → w = [a]) :
    ∃ A B : Chunks, D = A ++ [a] :: B ∧ A.flatten = l ∧ B.flatten = r := by
  induction D generalizing l with
  | nil => simp at he
  | cons w D ih =>
    rw [List.flatten_cons] at he
    by_cases hm : a ∈ w
    · rw [hs w (by simp) hm] at he ⊢
      cases l with
      | nil => exact ⟨[], D, rfl, rfl, by simpa using he⟩
      | cons b l => simp at he; simp [he.1.symm] at ha
    rcases List.append_eq_append_iff.mp he with ⟨t, rfl, ht⟩ | ⟨t, hwt, ht⟩
    · obtain ⟨A, B, hab, ha', hb⟩ := ih ht (fun h => ha (by simp [h]))
        (fun u hu => hs u (by simp [hu]))
      exact ⟨w :: A, B, by simp [hab], by simp [ha'], hb⟩
    · cases t with
      | nil =>
        simp only [List.append_nil] at hwt
        subst w
        obtain ⟨A, B, hab, ha', hb⟩ := ih (l := []) ht.symm (by simp)
          (fun u hu => hs u (by simp [hu]))
        exact ⟨l :: A, B, by simp [hab], by simp [ha'], hb⟩
      | cons b t =>
        rw [List.cons_append, List.cons.injEq] at ht
        exact (hm (by simp [hwt, ht.1])).elim

private theorem split_body {h n K : ℕ} {E : List Edge} (hw : WellFormed (n, E, K))
    {D : Chunks} (hn : ∀ w ∈ D, w ≠ []) (hs : ∀ a > n, ∀ w ∈ D, a ∈ w → w = [a])
    (hf : D.flatten = E.flatMap fun e => row h e ++ [tag n e]) :
    ∃ F : Edge → Chunks, D = E.flatMap (fun e => F e ++ [[tag n e]]) ∧
      ∀ e ∈ E, (F e).flatten = row h e := by
  induction E generalizing D with
  | nil =>
    have := chunks_le hn
    simp only [hf, List.flatMap_nil, List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at this
    exact ⟨fun _ => [], this, by simp⟩
  | cons e E ih =>
    have he := hw.2 e (by simp)
    obtain ⟨hne, hnd⟩ := List.nodup_cons.mp hw.1
    have ht : n < tag n e := by unfold tag; omega
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append] at hf
    obtain ⟨A, B, rfl, ha, hb⟩ := cut hf (fun hm => ht.not_ge (row_le he.1 he.2.1 hm))
      (hs _ ht)
    have hw' : WellFormed (n, E, K) := by
      refine ⟨hnd, fun d hd => ?_⟩
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hw.2 d (by simp [hd])
      exact ⟨h₁, h₂, h₃, fun h => h₄ (by simp [h])⟩
    obtain ⟨F, rfl, hF⟩ := ih hw'
      (fun w hw => hn w (by simp [hw])) (fun a ha w hw => hs a ha w (by simp [hw])) hb
    let G (d : Edge) := if d = e then A else F d
    have hg (d : Edge) (hd : d ∈ E) : G d = F d := by
      have hne' : d ≠ e := fun h => hne (h ▸ hd)
      simp [G, hne']
    refine ⟨G, ?_, ?_⟩
    · rw [List.flatMap_cons, List.append_assoc, List.singleton_append, show G e = A by simp [G]]
      rw [List.flatMap_congr (show ∀ d ∈ E, F d ++ [[tag n d]] = G d ++ [[tag n d]] from
        fun d hd => by rw [hg d hd])]
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · simpa [G] using ha
      · rw [hg d hd]; exact hF d hd

private theorem split_rows {h n K : ℕ} {E : List Edge} (hw : WellFormed (n, E, K))
    {D : Chunks} (hn : Normal D) (hf : D.flatten = text h n E) :
    ∃ F : Edge → Chunks, D = pack n E F ∧ ∀ e ∈ E, (F e).flatten = row h e := by
  have hs (a : ℕ) (ha : n < a) (w : List ℕ) (hw' : w ∈ D) (hm : a ∈ w) : w = [a] :=
    unique_literal hn (by rw [hf]; exact count_tag hw ha h) hw' hm
  have ht : n < finish n := by unfold finish; omega
  cases D with
  | nil => simp [text] at hf
  | cons w D =>
    have hm : finish n ∈ w := by
      have hne := (hn w (by simp)).1
      cases w with
      | nil => contradiction
      | cons a w => simp [text] at hf; simp [hf.1]
    have he := hs _ ht w (by simp) hm
    rw [he, List.flatten_cons, text, List.singleton_append, List.cons.injEq] at hf
    obtain ⟨F, hD, hF⟩ := split_body hw (fun x hx => (hn x (by simp [hx])).1)
      (fun a ha x hx => hs a ha x (by simp [hx])) hf.2
    exact ⟨F, by rw [he, hD]; rfl, hF⟩

/-! ### Where a saving comes from -/

private theorem in_pack {n : ℕ} {E : List Edge} {F : Edge → Chunks} {e : Edge}
    (he : e ∈ E) : F e <:+: pack n E F := by
  have h := ((List.singleton_infix_iff e E).mpr he).flatMap (fun d => F d ++ [[tag n d]])
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
  exact (List.infix_append_left.trans h).trans (List.infix_append_right (l₁ := [[finish n]]))

private theorem avoid {A B M : Chunks} {x : List ℕ} (hn : x ∉ M)
    (hm : M <:+: A ++ x :: B) : M <:+: A ∨ M <:+: B := by
  have empty {N : Chunks} (hp : N <+: x :: B) (h : x ∉ N) : N = [] := by
    cases N with
    | nil => rfl
    | cons y N =>
      obtain ⟨l, hl⟩ := hp
      rw [List.cons_append, List.cons.injEq] at hl
      exact (h (by simp [hl.1])).elim
  rcases List.infix_append_iff.mp hm with h | h | ⟨u, v, rfl, hu, hv⟩
  · exact Or.inl h
  · rcases List.infix_cons_iff.mp h with hp | hp
    · rw [empty hp hn]; simp
    · exact Or.inr hp
  · rw [empty hv (fun h => hn (by simp [h])), List.append_nil]
    exact Or.inl hu.isInfix

private theorem source_row {n : ℕ} {E : List Edge} {F : Edge → Chunks} {M : Chunks}
    (hm : M <:+: pack n E F) (hne : M ≠ []) (hl : ∀ a ∈ M.flatten, a ≤ n) :
    ∃ d ∈ E, M <:+: F d := by
  have hnot (a : ℕ) (ha : n < a) : [a] ∉ M := fun h =>
    ha.not_ge (hl a (List.mem_flatten.mpr ⟨[a], h, by simp⟩))
  have hb := (avoid (A := []) (hnot (finish n) (by unfold finish; omega)) hm).resolve_left
    (by simp [hne])
  clear hm
  induction E with
  | nil => simp [hne] at hb
  | cons d E ih =>
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append] at hb
    rcases avoid (hnot (tag n d) (by unfold tag; omega)) hb with hd | ht
    · exact ⟨d, by simp, hd⟩
    · obtain ⟨e, he, hi⟩ := ih ht
      exact ⟨e, by simp [he], hi⟩

-- In a row of length 2h+1 two disjoint factors cannot both be long.
private theorem long_inside {D M : Chunks} {w : List ℕ} {h : ℕ}
    (hd : D.flatten.length = 2 * h + 1) (hm : M <:+: D) (hl : h < M.flatten.length)
    (hw : w ∈ D) (hlt : h < w.length) : w ∈ M := by
  obtain ⟨A, B, rfl⟩ := hm
  rw [List.flatten_append, List.flatten_append, List.length_append, List.length_append] at hd
  rcases List.mem_append.mp hw with hu | hu
  · rcases List.mem_append.mp hu with hv | hv
    · have := (List.infix_of_mem_flatten hv).length_le
      omega
    · exact hv
  · have := (List.infix_of_mem_flatten hu).length_le
    omega

private def short (h : ℕ) (D : Chunks) : Bool := D.all fun w => decide (w.length ≤ h)

private theorem short_iff {h : ℕ} {D : Chunks} :
    short h D = true ↔ ∀ w ∈ D, w.length ≤ h := by
  simp [short]

private theorem saving {h n K : ℕ} (hh : 2 ≤ h) {E : List Edge} (hw : WellFormed (n, E, K))
    {F : Edge → Chunks} (hn : Normal (pack n E F)) (hf : ∀ e ∈ E, (F e).flatten = row h e)
    {e : Edge} (he : e ∈ E) {w : List ℕ} (hw' : w ∈ F e) (hl : h < w.length) :
    w.length = h + 1 ∧ ∃ d ∈ E, short h (F d) = true ∧ hits d e := by
  have hin : w <:+: row h e := hf e he ▸ List.infix_of_mem_flatten hw'
  have hv := hn w ((in_pack he).subset hw')
  obtain ⟨M, hm, hM, hflat⟩ := hv.2.resolve_left (by omega)
  obtain ⟨hu, hv, hloop, hrev⟩ := hw.2 e he
  obtain ⟨d, hd, hdm⟩ := source_row hm (by rintro rfl; simp at hM) (by
    rw [hflat]; exact fun _ ha => row_le hu hv (hin.subset ha))
  have hlt (v : List ℕ) (hv : v ∈ F d) (hlv : h < v.length) : v.length < w.length := by
    have hlen : (F d).flatten.length = 2 * h + 1 := by rw [hf d hd, row_length hh]
    have hm' := long_inside hlen hdm (by rwa [hflat]) hv hlv
    rw [← hflat]
    exact child_shorter (fun u hu => (hn u (hm.subset hu)).1) hM hm'
  have hne : e ≠ d := fun heq => (Nat.lt_irrefl _ (hlt w (heq ▸ hw') hl))
  have hother : w <:+: row h d := by rw [← hflat, ← hf d hd]; exact hdm.flatten
  obtain ⟨hde, hlen⟩ := common hh hne (fun h => hrev (h.symm ▸ hd)) hloop hin hother hl
  refine ⟨hlen, d, hd, short_iff.mpr ?_, hde⟩
  intro v hv
  by_contra! hgt
  have := hlt v hv hgt
  omega

/-! ### Accounting for the rows -/

private theorem cost_short {h : ℕ} {D : Chunks} (hs : ∀ w ∈ D, w.length ≤ h) :
    D.flatten.length ≤ cost h D := by
  rw [List.length_flatten, cost]
  apply List.sum_le_sum
  intro w hw
  have := hs w hw
  unfold price
  split <;> omega

private theorem cost_long {h : ℕ} (hh : 2 ≤ h) {D : Chunks} (hd : D.flatten.length = 2 * h + 1)
    {w : List ℕ} (hw : w ∈ D) (hl : w.length = h + 1) : 2 * h ≤ cost h D := by
  obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp hw
  rw [List.flatten_append, List.flatten_cons, List.length_append, List.length_append] at hd
  have ha : A.flatten.length ≤ cost h A := cost_short fun _ hv =>
    (List.infix_of_mem_flatten hv).length_le.trans (by omega)
  have hb : B.flatten.length ≤ cost h B := cost_short fun _ hv =>
    (List.infix_of_mem_flatten hv).length_le.trans (by omega)
  have hw' : price h w = h := by simp [price, hl, show h ≠ 0 by omega]
  unfold cost at *
  rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hw']
  omega

private theorem cost_pack (h n : ℕ) (E : List Edge) (F : Edge → Chunks) :
    cost h (pack n E F) = 1 + (E.map (fun e => cost h (F e) + 1)).sum := by
  induction E with
  | nil => simp [pack, cost, price]
  | cons e E ih =>
    simp only [pack, cost, List.flatMap_cons, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons, List.map_nil, List.sum_nil, price, List.length_singleton, ↓reduceIte] at ih ⊢
    omega

private theorem budget_sum (h : ℕ) (E : List Edge) (p : Edge → Bool) :
    (E.map (fun e => (2 * h + (if p e then 1 else 0)) + 1)).sum =
      (2 * h + 1) * E.length + (E.filter p).length := by
  induction E with
  | nil => simp
  | cons e E ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.mul_succ, List.filter_cons]
    cases hp : p e <;> simp <;> omega

private theorem lower {h n K : ℕ} (hh : 2 ≤ h) {E : List Edge} (hw : WellFormed (n, E, K))
    (hf : InternalMacroDataCompressionFeasible (withCost h (target h (n, E, K)))) :
    EdgeDominatingSetFeasible (n, E, K) := by
  obtain ⟨D, hd, hb, hn⟩ := extract_chunks (h := h) (by omega) hf
  change cost h D ≤ 1 + (2 * h + 1) * E.length + K at hb
  obtain ⟨F, rfl, hF⟩ := split_rows (h := h) hw hn hd
  let p := fun e => short h (F e)
  have hsave (e : Edge) (he : e ∈ E) (hs : p e ≠ true) :
      2 * h ≤ cost h (F e) ∧ ∃ d ∈ E, p d = true ∧ hits d e := by
    change short h (F e) ≠ true at hs
    rw [Ne, short_iff] at hs
    push Not at hs
    obtain ⟨w, hw', hl⟩ := hs
    obtain ⟨hlen, hd⟩ := saving hh hw hn hF he hw' hl
    exact ⟨cost_long hh (by rw [hF e he, row_length hh]) hw' hlen, hd⟩
  refine ⟨E.filter p, List.filter_sublist, ?_, ?_⟩
  · have hcost : (E.map (fun e => (2 * h + (if p e then 1 else 0)) + 1)).sum ≤
        (E.map (fun e => cost h (F e) + 1)).sum := by
      apply List.sum_le_sum
      intro e he
      apply Nat.add_le_add_right
      split
      · rename_i hs
        have hc := cost_short (short_iff.mp (show short h (F e) = true from hs))
        rwa [hF e he, row_length hh] at hc
      · rename_i hs
        exact (hsave e he hs).1
    rw [budget_sum] at hcost
    rw [cost_pack] at hb
    change (E.filter p).length ≤ K
    omega
  · intro e he
    by_cases hs : p e = true
    · exact ⟨e, List.mem_filter.mpr ⟨he, hs⟩, Or.inl rfl⟩
    obtain ⟨d, hd, hp, hde⟩ := (hsave e he hs).2
    exact ⟨d, List.mem_filter.mpr ⟨hd, hp⟩, hde⟩

/-! ### Constructing a partition from a dominating set -/

private def literal (v : List ℕ) : Chunks := v.map fun a => [a]

private theorem literal_flat (v : List ℕ) : (literal v).flatten = v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change a :: (literal v).flatten = a :: v
    rw [ih]

private theorem literal_cost (h : ℕ) (v : List ℕ) : cost h (literal v) = v.length := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change 1 + cost h (literal v) = v.length + 1
    omega

private theorem literal_single {v w : List ℕ} (hw : w ∈ literal v) : w.length = 1 := by
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hw
  rfl

private def available (S : List Edge) (v : ℕ) := ∃ d ∈ S, d.1 = v ∨ d.2 = v

open Classical in
private noncomputable def pieces (h : ℕ) (S : List Edge) (e : Edge) : Chunks :=
  if e ∈ S then literal (row h e)
  else if available S e.1 then endpoint h e.1 :: literal (runOf h e.2 ++ [0])
  else literal (0 :: runOf h e.1) ++ [endpoint h e.2]

private theorem row_left (h : ℕ) (e : Edge) :
    row h e = endpoint h e.1 ++ (runOf h e.2 ++ [0]) := by
  simp [row, endpoint]

private theorem row_right (h : ℕ) (e : Edge) :
    row h e = (0 :: runOf h e.1) ++ endpoint h e.2 := rfl

private theorem pieces_flat (h : ℕ) (S : List Edge) (e : Edge) :
    (pieces h S e).flatten = row h e := by
  unfold pieces
  split
  · exact literal_flat _
  split
  · rw [List.flatten_cons, literal_flat, row_left]
  · rw [List.flatten_append, literal_flat, List.flatten_singleton, row_right]

private theorem flatten_pack (h n : ℕ) (E S : List Edge) :
    (pack n E (pieces h S)).flatten = text h n E := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    simp only [pack, text, List.flatten_cons, List.singleton_append, List.cons.injEq,
      true_and, List.flatMap_cons, List.flatten_append, pieces_flat, List.flatten_nil] at ih ⊢
    rw [ih]

private theorem endpoint_length {h : ℕ} (hh : 2 ≤ h) (a : ℕ) :
    (endpoint h a).length = h + 1 := by
  simp only [endpoint, runOf, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]
  omega

private theorem pieces_cost {h : ℕ} (hh : 2 ≤ h) (S : List Edge) (e : Edge) :
    cost h (pieces h S e) = 2 * h + (if e ∈ S then 1 else 0) := by
  have hp (a : ℕ) : price h (endpoint h a) = h := by
    simp [price, endpoint_length hh, show h ≠ 0 by omega]
  unfold pieces
  split
  · rw [literal_cost, row_length hh]
  split
  · change price h (endpoint h e.1) + cost h (literal (runOf h e.2 ++ [0])) = _
    rw [hp, literal_cost, List.length_append, List.length_singleton, runOf, List.length_replicate]
    omega
  · have hc := literal_cost h (0 :: runOf h e.1)
    unfold cost at hc ⊢
    rw [List.map_append, List.sum_append, hc, List.map_cons, List.sum_cons, hp,
      List.map_nil, List.sum_nil, List.length_cons, runOf, List.length_replicate]
    omega

private theorem pieces_kind {h : ℕ} {S : List Edge} {e : Edge}
    (hd : ∃ d ∈ S, hits d e) {w : List ℕ} (hw : w ∈ pieces h S e) :
    w.length = 1 ∨ ∃ a, available S a ∧ w = endpoint h a := by
  unfold pieces at hw
  split at hw
  · exact Or.inl (literal_single hw)
  split at hw
  · rename_i ha
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr ⟨_, ha, rfl⟩
    · exact Or.inl (literal_single hw)
  · rename_i ha
    rcases List.mem_append.mp hw with hw | hw
    · exact Or.inl (literal_single hw)
    refine Or.inr ⟨e.2, ?_, List.mem_singleton.mp hw⟩
    obtain ⟨d, hd, hde⟩ := hd
    rcases hde with hde | hde | hde | hde
    · exact (ha ⟨d, hd, Or.inl hde⟩).elim
    · exact ⟨d, hd, Or.inl hde⟩
    · exact (ha ⟨d, hd, Or.inr hde⟩).elim
    · exact ⟨d, hd, Or.inr hde⟩

private theorem pieces_normal {h : ℕ} (hh : 2 ≤ h) (n : ℕ) {E S : List Edge}
    (hs : S ⊆ E) (hd : ∀ e ∈ E, ∃ d ∈ S, hits d e) : Normal (pack n E (pieces h S)) := by
  intro w hw
  have hk : w.length = 1 ∨ ∃ a, available S a ∧ w = endpoint h a := by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inl rfl
    obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp hw
    rcases List.mem_append.mp hm with h | h
    · exact pieces_kind (hd e he) h
    · rw [List.mem_singleton.mp h]; exact Or.inl rfl
  rcases hk with hl | ⟨a, ⟨d, hd, ha⟩, rfl⟩
  · exact ⟨by rintro rfl; simp at hl, Or.inl hl⟩
  have hi : endpoint h a <:+: row h d := by
    rcases ha with rfl | rfl
    · rw [row_left]; exact List.infix_append_left
    · rw [row_right]; exact List.infix_append_right
  have hsub : literal (row h d) <:+: pack n E (pieces h S) := by
    have hp := in_pack (F := pieces h S) (n := n) (hs hd)
    rwa [show pieces h S d = literal (row h d) by simp [pieces, hd]] at hp
  refine ⟨by simp [endpoint], Or.inr ⟨literal (endpoint h a),
    (hi.map (fun a => [a])).trans hsub, ?_, literal_flat _⟩⟩
  rw [literal, List.length_map, endpoint_length hh]
  omega

private theorem upper {h n K : ℕ} (hh : 2 ≤ h) {E : List Edge} (hw : WellFormed (n, E, K))
    (hf : EdgeDominatingSetFeasible (n, E, K)) :
    ExternalMacroDataCompression.WellFormed (withCost h (target h (n, E, K))) ∧
      InternalMacroDataCompressionFeasible (withCost h (target h (n, E, K))) := by
  obtain ⟨S, hs, hK, hd⟩ := hf
  have ho : ∀ a ∈ text h n E, a < finish n + 1 := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.lt_succ_self _
    obtain ⟨e, he, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨hu, hv, _⟩ := hw.2 e he
    change e.1 < n at hu
    change e.2 < n at hv
    rcases List.mem_append.mp ha with ha | ha
    · have := row_le hu hv ha
      unfold finish
      omega
    · rw [List.mem_singleton.mp ha]
      exact (tag_lt hu hv).trans (Nat.lt_succ_self _)
  have hpos : 0 < 1 + (2 * h + 1) * E.length + K := by omega
  refine ⟨⟨ho, Nat.lt_of_lt_of_le (by decide : 0 < 2) hh, hpos⟩, ?_⟩
  change InternalMacroDataCompressionFeasible
    (finish n + 1, text h n E, h, 1 + (2 * h + 1) * E.length + K)
  rw [← flatten_pack h n E S]
  refine reconstruct (by omega) (by rwa [flatten_pack]) ?_ (pieces_normal hh n hs.subset hd)
  let p := fun e => decide (e ∈ S)
  have hlen : (E.filter p).length ≤ S.length := by
    apply (hw.1.sublist List.filter_sublist).length_le_of_subset
    intro e he
    exact of_decide_eq_true (List.mem_filter.mp he).2
  have hm : (fun e => cost h (pieces h S e) + 1) =
      (fun e => (2 * h + (if p e then 1 else 0)) + 1) := by
    funext e
    simp [pieces_cost hh, p]
  rw [cost_pack, hm, budget_sum]
  change S.length ≤ K at hK
  omega

/-! ### The map on encoded instances -/

open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open GraphColoring.Verification (ok ok_self_iff_wellFormed gcCheck isPolyTime_gcCheck)

private theorem raw_run (h : ℕ) : PolyRaw (runOf h) := by
  unfold runOf
  induction h - 1 with
  | zero => exact PolyRaw.nil
  | succ i ih =>
    simp only [List.replicate_succ]
    exact PolyRaw.succ.cons ih

private theorem raw_target (h : ℕ) : PolyRaw (target h) := by
  have add : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := BinaryNatArith.natAdd_raw
  have mul : PolyRaw (fun p : ℕ × ℕ => p.1 * p.2) := BinaryNatArith.natMul_raw
  have hn : PolyRaw (fun i : EdgeDominatingSetInstance => i.1) := PolyRaw.fst
  have he : PolyRaw (fun i : EdgeDominatingSetInstance => i.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hk : PolyRaw (fun i : EdgeDominatingSetInstance => i.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have hfinish : PolyRaw (fun i : EdgeDominatingSetInstance => finish i.1) :=
    ((hn.comp PolyRaw.succ).pair ((hn.pair hn).comp mul)).comp add
  have hwords : PolyRaw (fun i : EdgeDominatingSetInstance =>
      i.2.1.flatMap (fun e => row h e ++ [tag i.1 e])) := by
    apply PolyRaw.listFlatMap (f := fun i e => row h e ++ [tag i.1 e]) he
    have hu : PolyRaw (fun p : EdgeDominatingSetInstance × Edge => p.2.1) :=
      PolyRaw.snd.comp PolyRaw.fst
    have hv : PolyRaw (fun p : EdgeDominatingSetInstance × Edge => p.2.2) :=
      PolyRaw.snd.comp PolyRaw.snd
    have hn' : PolyRaw (fun p : EdgeDominatingSetInstance × Edge => p.1.1) :=
      PolyRaw.fst.comp hn
    have ht : PolyRaw (fun p : EdgeDominatingSetInstance × Edge => tag p.1.1 p.2) :=
      ((((hn'.comp PolyRaw.succ).pair ((hn'.pair hu).comp mul)).comp add).pair hv).comp add
    exact (((PolyRaw.const 0).cons (hu.comp (raw_run h))).append
      ((PolyRaw.const 0).cons ((hv.comp (raw_run h)).append (PolyRaw.const [0])))).append
        ht.singleton
  have hm := ((PolyRaw.const (2 * h + 1)).pair (he.comp PolyRaw.length)).comp mul
  have hb := ((((PolyRaw.const 1).pair hm).comp add).pair hk).comp add
  exact (hfinish.comp PolyRaw.succ).pair ((hfinish.cons hwords).pair hb)

-- Check the edge list by assigning every vertex its own number as color.
private def checkGraph (i : EdgeDominatingSetInstance) := ok i.1 i.1 i.2.1 i.2.1

private theorem raw_check : PolyRaw checkGraph := by
  have hn : PolyRaw (fun i : EdgeDominatingSetInstance => i.1) := PolyRaw.fst
  have he : PolyRaw (fun i : EdgeDominatingSetInstance => i.2.1) := PolyRaw.snd.comp PolyRaw.fst
  obtain ⟨G, hG, hg⟩ := hn.pair (he.pair hn)
  obtain ⟨W, hW, hw⟩ := he
  refine ⟨fun x => bitEncode (gcCheck (G x) (W x)),
    ((StreamScan.polyPair hG hW).comp isPolyTime_gcCheck).comp polyEncode, ?_⟩
  rintro ⟨n, E, K⟩
  simp only [hg, hw, gcCheck, bitDecode_bitEncode, checkGraph]

private def reject : InternalMacroDataCompressionFixedPointerCostInstance := (0, [], 0)

private def convert (h : ℕ) (i : EdgeDominatingSetInstance) :=
  if checkGraph i then target h i else reject

private theorem reduction (h : ℕ) (hh : 2 ≤ h) :
    Cslib.Complexity.PolyManyOneRed edgeDominatingSetDec
      (internalMacroDataCompressionFixedPointerCostDec h) := by
  classical
  have hc : PolyCanonical EdgeDominatingSetInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)
  have hd : FrameLoop.PolyDecodable EdgeDominatingSetInstance :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
        FrameLoop.polyDecodable_nat)) FrameLoop.polyDecodable_nat)
  have hp : PolyRaw (convert h) := raw_check.ite (raw_target h) (PolyRaw.const reject)
  refine ⟨fun x => bitEncode ((bitDecode x).elim reject (convert h)),
    (PolyRaw.decodeElim hc hd hp reject).comp polyEncode, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  unfold edgeDominatingSetDec internalMacroDataCompressionFixedPointerCostDec
  simp only [bitDecode_bitEncode]
  cases hx : bitDecode (α := EdgeDominatingSetInstance) x with
  | none => simp [reject, withCost, ExternalMacroDataCompression.WellFormed]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    have he : checkGraph (n, E, K) = true ↔ WellFormed (n, E, K) := ok_self_iff_wellFormed n E
    simp only [Option.elim_some, decide_eq_true_eq, convert, he]
    by_cases hw : WellFormed (n, E, K)
    · simp only [hw, true_and, ↓reduceIte]
      exact ⟨upper hh hw, fun h => lower hh hw h.2⟩
    · simp [hw, reject, withCost, ExternalMacroDataCompression.WellFormed]

/-- **SAT reduces to INTERNAL MACRO DATA COMPRESSION for every fixed pointer cost `h ≥ 2`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR23], comment; Storer and
Szymanski (1982). -/
public theorem satDec_polyManyOneRed_internalMacroDataCompressionFixedPointerCost (h : ℕ)
    (hh : 2 ≤ h) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (internalMacroDataCompressionFixedPointerCostDec h) :=
  satDec_polyManyOneRed_edgeDominatingSet.trans (reduction h hh)

end MetaMathlibExt.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost
