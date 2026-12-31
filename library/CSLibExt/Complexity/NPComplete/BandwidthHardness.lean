/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BandwidthMemNP
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to BANDWIDTH
-/

namespace MetaMathlibExt.Complexity.NPComplete.Bandwidth

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open Cslib.Complexity.PolynomialEncoding BinaryNatArith FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)
open MaximumLeafSpanningTree (inListRaw pairEqRaw pairEqRaw_eq)

private abbrev Word := List Bool

private structure Gadget where
  n : ℕ
  k : ℕ
  es : Word

private structure Ranking (n : ℕ) (r : ℕ → ℕ) : Prop where
  lt : ∀ i < n, r i < n
  inj : ∀ i < n, ∀ j < n, r i = r j → i = j

namespace Ranking

variable {n : ℕ} {r : ℕ → ℕ}

private theorem of_perm {l : List ℕ} (h : l.Perm (List.range n)) : Ranking n l.idxOf := by
  have hm (i) (hi : i < n) := h.mem_iff.mpr (List.mem_range.mpr hi)
  constructor
  · intro i hi
    simpa only [h.length_eq, List.length_range] using List.idxOf_lt_length_of_mem (hm i hi)
  · exact fun i hi _ _ => (List.idxOf_inj (hm i hi)).mp

private theorem sorted (n : ℕ) (w : ℕ → ℕ) : ∃ l : List ℕ, l.Perm (List.range n) ∧
    ∀ x < n, ∀ y < n, w x < w y → l.idxOf x < l.idxOf y := by
  let cmp := fun a b => decide (w a ≤ w b)
  let l := (List.range n).mergeSort cmp
  have hp : l.Perm (List.range n) := List.mergeSort_perm _ _
  have hs : l.Pairwise (fun a b => cmp a b = true) := List.pairwise_mergeSort
    (by simp only [cmp, decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
    (by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _) _
  refine ⟨l, hp, fun x hx y hy h => ?_⟩
  have hm (i) (hi : i < n) := hp.mem_iff.mpr (List.mem_range.mpr hi)
  rcases lt_trichotomy (l.idxOf x) (l.idxOf y) with h' | h' | h'
  · exact h'
  · exact False.elim (h.ne (congrArg w ((List.idxOf_inj (hm x hx)).mp h')))
  · have hle := List.pairwise_iff_getElem.mp hs _ _ (List.idxOf_lt_length_of_mem (hm y hy))
      (List.idxOf_lt_length_of_mem (hm x hx)) h'
    simp only [cmp, List.getElem_idxOf, decide_eq_true_eq] at hle
    exact False.elim (h.not_ge hle)

private theorem flip (h : Ranking n r) : Ranking n (fun i => n - 1 - r i) := by
  constructor
  · intro i hi
    omega
  · intro i hi j hj he
    exact h.inj i hi j hj (by have := h.lt i hi; have := h.lt j hj; omega)

private def pre (n : ℕ) (r : ℕ → ℕ) (b : ℕ) := (Finset.range n).filter fun i => r i < b
private def post (n : ℕ) (r : ℕ → ℕ) (b : ℕ) := (Finset.range n).filter fun i => b ≤ r i

private theorem mem_pre {b i : ℕ} : i ∈ pre n r b ↔ i < n ∧ r i < b := by simp [pre]
private theorem mem_post {b i : ℕ} : i ∈ post n r b ↔ i < n ∧ b ≤ r i := by simp [post]

private theorem cards (h : Ranking n r) {b : ℕ} (hb : b ≤ n) :
    (pre n r b).card = b ∧ (post n r b).card = n - b := by
  have hsum : (pre n r b).card + (post n r b).card = n := by
    simpa only [pre, post, not_lt, Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range n) (fun i => r i < b)
  have h₁ : (pre n r b).card ≤ (Finset.range b).card := by
    apply Finset.card_le_card_of_injOn r
    · exact fun _ hi => Finset.mem_range.mpr (mem_pre.mp hi).2
    · exact fun _ hi _ hj => h.inj _ (mem_pre.mp hi).1 _ (mem_pre.mp hj).1
  have h₂ : (post n r b).card ≤ (Finset.Ico b n).card := by
    apply Finset.card_le_card_of_injOn r
    · exact fun _ hi => Finset.mem_Ico.mpr ⟨(mem_post.mp hi).2, h.lt _ (mem_post.mp hi).1⟩
    · exact fun _ hi _ hj => h.inj _ (mem_post.mp hi).1 _ (mem_post.mp hj).1
  rw [Finset.card_range] at h₁
  rw [Nat.card_Ico] at h₂
  omega

end Ranking

open Ranking (pre post mem_pre mem_post)

namespace Gadget

variable (g : Gadget)

private def p := g.n + g.k + 1
private def copies := g.k * g.k
private def a := 2 * g.k * g.copies
private def d := g.copies + 1
private def left := g.p * g.a
private def right := g.p * g.p * g.d
private def size := g.left + g.right
private def cut := g.n * g.a + g.k * g.k * g.d
private def bound := g.size - (g.cut + 1)

private def good (u v : ℕ) : Bool :=
  decide (u < g.n) && decide (v < g.n) &&
    (decide (v ≤ u) || inListRaw g.es (bitEncode (u, v)))

private def u (y : ℕ) := (y - g.left) / g.d / g.p
private def v (y : ℕ) := (y - g.left) / g.d % g.p
private def level (y : ℕ) := (y - g.left) % g.d
private def valid (y : ℕ) := decide (g.level y < g.copies) || g.good (g.u y) (g.v y)

private def gap (x y : ℕ) :=
  decide (x < g.left) && decide (g.left ≤ y) && g.valid y &&
    !(decide (x / g.a = g.u y) || decide (x / g.a = g.v y))

private def edges := ((List.range g.size) ×ˢ (List.range g.size)).filter fun e =>
  decide (e.1 < e.2) && !g.gap e.1 e.2

private def target : BandwidthInstance := (g.size, g.edges, g.bound)

private def hasClique := ∃ s : Finset ℕ, s.card = g.k ∧
  ∀ i ∈ s, ∀ j ∈ s, g.good i j = true

private theorem mem {x y : ℕ} : (x, y) ∈ g.edges ↔ x < y ∧ y < g.size ∧ g.gap x y = false := by
  simp only [edges, List.mem_filter, List.mem_product, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true']
  grind

private theorem wf : WellFormed g.target := by
  refine ⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩
  rintro ⟨x, y⟩ he
  obtain ⟨h, hy, -⟩ := g.mem.mp he
  exact ⟨h.trans hy, hy, h.ne, fun hr => h.not_gt (g.mem.mp hr).1⟩

private theorem p_pos : 0 < g.p := Nat.succ_pos _
private theorem d_pos : 0 < g.d := Nat.succ_pos _

private theorem budget {r x t : ℕ} (hr : r + x = g.n + g.k) (ht : g.copies ≤ t)
    (he : x = g.k → g.d ≤ t) : g.cut ≤ r * g.a + x * x * t := by
  have hsum := congrArg (· * g.a) hr
  by_cases h : x = g.k
  · subst x
    have : r = g.n := by omega
    rw [this, cut]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (he rfl)) _
  have hsq : 2 * g.k * x + 1 ≤ x * x + g.k * g.k := by
    rcases lt_or_gt_of_ne h with h | h
    · nlinarith [Nat.mul_le_mul (show x + 1 ≤ g.k from h) (show x + 1 ≤ g.k from h)]
    · nlinarith [Nat.mul_le_mul (show g.k + 1 ≤ x from h) (show g.k + 1 ≤ x from h)]
  have hmul := Nat.mul_le_mul_right g.copies hsq
  have hle := Nat.mul_le_mul_left (x * x) ht
  simp only [cut, a, d, copies] at hsum hmul hle ⊢
  nlinarith only [hsum, hmul, hle]

private theorem cut_le_left : g.cut ≤ g.left := by
  have h := g.budget (r := g.n + g.k) (x := 0) (t := g.d) rfl (Nat.le_succ _) (fun _ => le_rfl)
  simp only [zero_mul, add_zero] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

private theorem cut_le_right : g.cut ≤ g.right := by
  have h := g.budget (r := 0) (x := g.n + g.k) (t := g.d) (zero_add _) (Nat.le_succ _)
    (fun _ => le_rfl)
  simp only [zero_mul, zero_add] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_self_le_mul_self_iff.mpr (Nat.le_succ _)))

private theorem cut_lt : g.cut < g.size := by
  have h := g.cut_le_left
  have hr : 0 < g.right := Nat.mul_pos (Nat.mul_pos g.p_pos g.p_pos) g.d_pos
  unfold size
  omega

private theorem block_lt {i j m b : ℕ} (hi : i < m) (hj : j < b) : b * i + j < m * b := by
  have h := Nat.mul_le_mul_left b hi
  rw [Nat.mul_succ, Nat.mul_comm b m] at h
  omega

private theorem unpair {i j b : ℕ} (hj : j < b) :
    (b * i + j) / b = i ∧ (b * i + j) % b = j :=
  (Nat.div_mod_unique (by omega : 0 < b)).mpr ⟨Nat.add_comm _ _, hj⟩

private theorem group_lt {x : ℕ} (hx : x < g.left) : x / g.a < g.p := by
  have ha : 0 < g.a := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hx)
  exact (Nat.div_lt_iff_lt_mul ha).mpr hx

private def point (z : ℕ × ℕ × ℕ) := g.left + (g.d * (g.p * z.1 + z.2.1) + z.2.2)

private theorem decode {i j b : ℕ} (hj : j < g.p) (hb : b < g.d) :
    g.u (g.point (i, j, b)) = i ∧ g.v (g.point (i, j, b)) = j ∧
      g.level (g.point (i, j, b)) = b := by
  simp only [u, v, level, point, Nat.add_sub_cancel_left, (unpair hb).1, (unpair hb).2,
    (unpair hj).1, (unpair hj).2, and_self]

private theorem bounds {y : ℕ} (hl : g.left ≤ y) (hy : y < g.size) :
    g.u y < g.p ∧ g.v y < g.p ∧ g.level y < g.d ∧ g.point (g.u y, g.v y, g.level y) = y := by
  refine ⟨?_, Nat.mod_lt _ g.p_pos, Nat.mod_lt _ g.d_pos, ?_⟩
  · rw [u, Nat.div_lt_iff_lt_mul g.p_pos, Nat.div_lt_iff_lt_mul g.d_pos]
    unfold size right at hy
    omega
  · simp only [point, u, v, level, Nat.div_add_mod, Nat.add_sub_of_le hl]

private def box (s : Finset ℕ) (t : ℕ) := (s ×ˢ (s ×ˢ Finset.range t)).image g.point

private theorem box_card {s : Finset ℕ} {t : ℕ} (hs : ∀ i ∈ s, i < g.p) (ht : t ≤ g.d) :
    (g.box s t).card = s.card * s.card * t := by
  rw [box, Finset.card_image_of_injOn, Finset.card_product, Finset.card_product,
    Finset.card_range, Nat.mul_assoc]
  rintro ⟨i, j, b⟩ h ⟨i', j', b'⟩ h' eq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h h'
  have hd := g.decode (i := i) (hs _ h.2.1) (h.2.2.trans_le ht)
  rw [eq] at hd
  obtain ⟨h₁, h₂, h₃⟩ := g.decode (i := i') (hs _ h'.2.1) (h'.2.2.trans_le ht)
  exact Prod.ext (hd.1.symm.trans h₁) (Prod.ext (hd.2.1.symm.trans h₂) (hd.2.2.symm.trans h₃))

private def score (r : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x < g.left then r (x / g.a)
  else g.p + if g.valid x then min (r (g.u x)) (r (g.v x)) else 0

private structure Layout (r f : ℕ → ℕ) : Prop where
  groups : Ranking g.p r
  rank : Ranking g.size f
  mono : ∀ i < g.size, ∀ j < g.size, g.score r i < g.score r j → f i < f j

variable {g} {r f : ℕ → ℕ}

private theorem Layout.sides (h : g.Layout r f) (x : ℕ) (hx : x < g.size) :
    f x < g.left ↔ x < g.left := by
  have hset : pre g.size f g.left = Finset.range g.left := by
    have hc := (h.rank.cards (show g.left ≤ g.size from Nat.le_add_right _ _)).1
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hc, Finset.card_range])
    intro y hy
    obtain ⟨hy', hfy⟩ := mem_pre.mp hy
    by_contra hn
    have hyL := not_lt.mp (mt Finset.mem_range.mpr hn)
    have hs : Finset.range g.left ⊆ pre g.size f (f y) := by
      intro i hi
      have hiL := Finset.mem_range.mp hi
      have hi' : i < g.size := hiL.trans_le (Nat.le_add_right _ _)
      refine mem_pre.mpr ⟨hi', h.mono _ hi' _ hy' ?_⟩
      rw [score, ite_eq_left hiL, score, ite_eq_right hyL.not_gt]
      exact (h.groups.lt _ (g.group_lt hiL)).trans_le (Nat.le_add_right _ _)
    have hh := Finset.card_le_card hs
    rw [Finset.card_range, (h.rank.cards (h.rank.lt y hy').le).1] at hh
    exact hfy.not_ge hh
  have hh : x ∈ pre g.size f g.left ↔ x ∈ Finset.range g.left := by rw [hset]
  simpa only [mem_pre, hx, true_and, Finset.mem_range] using hh

private theorem Layout.earlier (h : g.Layout r f) {x : ℕ} (hx : x < g.left) :
    r (x / g.a) * g.a ≤ f x := by
  have hx' : x < g.size := hx.trans_le (Nat.le_add_right _ _)
  have hr := h.groups.lt _ (g.group_lt hx)
  have hle : ((pre g.p r (r (x / g.a))) ×ˢ Finset.range g.a).card ≤
      (pre g.size f (f x)).card := by
    apply Finset.card_le_card_of_injOn (fun z => g.a * z.1 + z.2)
    · rintro ⟨i, j⟩ hz
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hz
      obtain ⟨hi, hir⟩ := mem_pre.mp hi
      have hj' := Finset.mem_range.mp hj
      have hl : g.a * i + j < g.left := block_lt hi hj'
      have hz' : g.a * i + j < g.size := hl.trans_le (Nat.le_add_right _ _)
      refine mem_pre.mpr ⟨hz', h.mono _ hz' _ hx' ?_⟩
      rw [score, ite_eq_left hl, (unpair hj').1, score, ite_eq_left hx]
      exact hir
    · rintro ⟨i, j⟩ hz ⟨i', j'⟩ hz' he
      have h₁ := unpair (i := i) (Finset.mem_range.mp (Finset.mem_product.mp hz).2)
      have h₂ := unpair (i := i') (Finset.mem_range.mp (Finset.mem_product.mp hz').2)
      change g.a * i + j = g.a * i' + j' at he
      rw [he] at h₁
      exact Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2)
  rwa [Finset.card_product, (h.groups.cards hr.le).1, Finset.card_range,
    (h.rank.cards (h.rank.lt x hx').le).1] at hle

private theorem Layout.later (h : g.Layout r f) {y b t : ℕ} (hy : y < g.size)
    (hyb : g.score r y ≤ g.p + b) (ht : t ≤ g.d)
    (hgood : g.copies < t → ∀ i ∈ post g.p r (b + 1), ∀ j ∈ post g.p r (b + 1),
      g.good i j = true) :
    let s := post g.p r (b + 1)
    s.card * s.card * t ≤ g.size - (f y + 1) := by
  intro s
  have hs (i) (hi : i ∈ s) := (mem_post.mp hi).1
  rw [← g.box_card hs ht, ← (h.rank.cards (show f y + 1 ≤ g.size from h.rank.lt _ hy)).2]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨⟨i, j, c⟩, hm, rfl⟩ := Finset.mem_image.mp hz
  simp only [Finset.mem_product, Finset.mem_range] at hm
  obtain ⟨hi, hj, hc⟩ := hm
  have hcd := hc.trans_le ht
  have hl : g.left ≤ g.point (i, j, c) := Nat.le_add_right _ _
  have hz' : g.point (i, j, c) < g.size :=
    Nat.add_lt_add_left (block_lt (block_lt (hs _ hi) (hs _ hj)) hcd) _
  refine mem_post.mpr ⟨hz', h.mono _ hy _ hz' ?_⟩
  obtain ⟨hu, hv, hc'⟩ := g.decode (i := i) (hs _ hj) hcd
  have hg : g.valid (g.point (i, j, c)) = true := by
    rw [valid, hu, hv, hc', Bool.or_eq_true, decide_eq_true_eq]
    exact or_iff_not_imp_left.mpr fun h' => hgood (by omega) _ hi _ hj
  apply hyb.trans_lt
  rw [score, ite_eq_right hl.not_gt, ite_eq_left hg, hu, hv]
  exact Nat.add_lt_add_left (lt_min (mem_post.mp hi).2 (mem_post.mp hj).2) _

private theorem Layout.cross (h : g.Layout r f)
    (htail : ∀ b, (post g.p r (b + 1)).card = g.k →
      ∀ i ∈ post g.p r (b + 1), ∀ j ∈ post g.p r (b + 1), g.good i j = true)
    {x y : ℕ} (hx : x < g.left) (hl : g.left ≤ y) (hy : y < g.size)
    (he : g.gap x y = false) : f y ≤ f x + g.bound := by
  let b := r (x / g.a)
  let s := post g.p r (b + 1)
  let t := if s.card = g.k then g.d else g.copies
  have hb : b < g.p := h.groups.lt _ (g.group_lt hx)
  have hsum : b + s.card = g.n + g.k := by
    have hc : s.card = g.p - (b + 1) := (h.groups.cards hb).2
    unfold p at hb hc
    omega
  have ht : g.copies ≤ t ∧ t ≤ g.d := by unfold t d; split <;> omega
  have hbudget := g.budget hsum ht.1 (fun e => by simp [t, e])
  have hscore : g.score r y ≤ g.p + b := by
    rw [score, ite_eq_right hl.not_gt]
    apply Nat.add_le_add_left
    split
    next hval =>
      by_cases heq : x / g.a = g.u y
      · exact (min_le_left _ _).trans (le_of_eq (congrArg r heq.symm))
      have heq' : x / g.a = g.v y := by
        by_contra hn
        simp [gap, hx, hl, hval, heq, hn] at he
      exact (min_le_right _ _).trans (le_of_eq (congrArg r heq'.symm))
    next => exact Nat.zero_le _
  have hlater := h.later hy hscore ht.2 (fun h' => htail b (by
    change s.card = g.k
    by_contra hn
    simp [t, hn] at h'))
  change s.card * s.card * t ≤ g.size - (f y + 1) at hlater
  have hearlier : b * g.a ≤ f x := h.earlier hx
  have := h.rank.lt y hy
  unfold bound
  omega

variable (g)

private theorem build (h : g.hasClique) : BandwidthFeasible g.target := by
  obtain ⟨s, hc, hg⟩ := h
  obtain ⟨l, hp, hs⟩ := Ranking.sorted g.p (fun i => if i ∈ s then 1 else 0)
  let r := l.idxOf
  have hr : Ranking g.p r := Ranking.of_perm hp
  have htail (b) (hb : (post g.p r (b + 1)).card = g.k) :
      ∀ i ∈ post g.p r (b + 1), ∀ j ∈ post g.p r (b + 1), g.good i j = true := by
    have hsub : post g.p r (b + 1) ⊆ s := by
      intro i hi
      by_contra hn
      have hsub' : s ⊆ post g.p r (b + 1) := by
        intro j hj
        have hj' : j < g.n := by simpa [good] using hg j hj j hj
        have hjp : j < g.p := by unfold p; omega
        have hij : r i < r j := hs i (mem_post.mp hi).1 j hjp (by simp [hn, hj])
        exact mem_post.mpr ⟨hjp, (mem_post.mp hi).2.trans hij.le⟩
      exact hn ((Finset.eq_of_subset_of_card_le hsub' (by omega)).symm ▸ hi)
    exact fun i hi j hj => hg i (hsub hi) j (hsub hj)
  obtain ⟨perm, hperm, horder⟩ := Ranking.sorted g.size (g.score r)
  let f := perm.idxOf
  have hL : g.Layout r f := ⟨hr, Ranking.of_perm hperm, horder⟩
  refine ⟨perm, hperm, ?_⟩
  rintro ⟨x, y⟩ he
  obtain ⟨hxy, hy, hgap⟩ := g.mem.mp he
  have hx := hxy.trans hy
  have h₁ := hL.sides x hx
  have h₂ := hL.sides y hy
  have h₃ := hL.rank.lt x hx
  have h₄ := hL.rank.lt y hy
  have h₅ := g.cut_le_left
  have h₆ := g.cut_le_right
  have h₇ : g.size = g.left + g.right := rfl
  change Nat.dist (f x) (f y) ≤ g.bound
  have hcross : x < g.left → g.left ≤ y → f y ≤ f x + g.bound :=
    fun hxl hyl => hL.cross htail hxl hyl hy hgap
  unfold Nat.dist bound at *
  omega

private theorem gap_iff {x y : ℕ} : g.gap x y = true ↔ x < g.left ∧ g.left ≤ y ∧
    g.valid y = true ∧ x / g.a ≠ g.u y ∧ x / g.a ≠ g.v y := by
  simp [gap, and_assoc]

private theorem recover_sets {A B : Finset ℕ} (ha : A.card = g.n * g.a + 1)
    (hb : B.card = g.k * g.k * g.d) (h : ∀ x ∈ A, ∀ y ∈ B, g.gap x y = true)
    (hbnd : ∀ y ∈ B, y < g.size) (hk : 0 < g.k) : g.hasClique := by
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp
    (show 0 < B.card by rw [hb]; exact Nat.mul_pos (Nat.mul_pos hk hk) g.d_pos)
  let t := A.image (· / g.a)
  let s := Finset.range g.p \ t
  have hA (x) (hx : x ∈ A) : x < g.left := (g.gap_iff.mp (h x hx y₀ hy₀)).1
  have hsub : t ⊆ Finset.range g.p := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (g.group_lt (hA x hx))
  have hcard : A.card ≤ (t ×ˢ Finset.range g.a).card := by
    apply Finset.card_le_card_of_injOn (fun x => (x / g.a, x % g.a))
    · intro x hx
      have hp : 0 < g.a := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt (hA x hx))
      exact Finset.mk_mem_product (Finset.mem_image_of_mem _ hx)
        (Finset.mem_range.mpr (Nat.mod_lt _ hp))
    · intro x _ y _ he
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
      rw [← Nat.div_add_mod x g.a, h₁, h₂, Nat.div_add_mod]
  rw [Finset.card_product, Finset.card_range, ha] at hcard
  have ht : g.n < t.card := lt_of_not_ge fun hn =>
    (Nat.not_succ_le_self _ (hcard.trans (Nat.mul_le_mul_right _ hn)))
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_range] at hsum
  have hle : s.card ≤ g.k := by
    change s.card + t.card = g.n + g.k + 1 at hsum
    omega
  have hs (i) (hi : i ∈ s) := Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
  have hB : B ⊆ g.box s g.d := by
    intro y hy
    have hl := (g.gap_iff.mp (h x₀ hx₀ y hy)).2.1
    obtain ⟨hu, hv, hd, he⟩ := g.bounds hl (hbnd y hy)
    have avoid (i) (hi : i < g.p) (heq : i = g.u y ∨ i = g.v y) : i ∈ s := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hi, ?_⟩
      intro hi'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi'
      have hh := (g.gap_iff.mp (h x hx y hy)).2.2.2
      exact heq.elim hh.1 hh.2
    exact Finset.mem_image.mpr ⟨(g.u y, g.v y, g.level y), Finset.mk_mem_product
      (avoid _ hu (.inl rfl)) (Finset.mk_mem_product (avoid _ hv (.inr rfl))
        (Finset.mem_range.mpr hd)), he⟩
  have hsize := Finset.card_le_card hB
  rw [hb, g.box_card hs le_rfl] at hsize
  have hc := hle.antisymm (Nat.mul_self_le_mul_self_iff.mp
    (Nat.le_of_mul_le_mul_right hsize g.d_pos))
  have heq : B = g.box s g.d := Finset.eq_of_subset_of_card_le hB (by
    rw [hb, g.box_card hs le_rfl, hc])
  refine ⟨s, hc, fun i hi j hj => ?_⟩
  have hy : g.point (i, j, g.copies) ∈ B := by
    rw [heq]
    exact Finset.mem_image.mpr ⟨_, Finset.mk_mem_product hi (Finset.mk_mem_product hj
      (Finset.mem_range.mpr (Nat.lt_succ_self g.copies))), rfl⟩
  have hv := (g.gap_iff.mp (h x₀ hx₀ _ hy)).2.2.1
  obtain ⟨h₁, h₂, h₃⟩ := g.decode (i := i) (hs _ hj) (Nat.lt_succ_self g.copies)
  simpa [valid, h₁, h₂, h₃] using hv

private def Far (r : ℕ → ℕ) : Prop := ∀ x < g.size, ∀ y < g.size,
  r x + g.bound < r y → g.gap x y = true ∨ g.gap y x = true

private theorem recover_order {r : ℕ → ℕ} (hr : Ranking g.size r) (hf : g.Far r)
    (hk : 0 < g.k) {x₀ : ℕ} (hx : x₀ < g.left) (hz : r x₀ = 0) : g.hasClique := by
  let A := pre g.size r (g.n * g.a + 1)
  let B := post g.size r (g.size - g.k * g.k * g.d)
  have hcut := g.cut_lt
  unfold cut at hcut
  have ha : A.card = g.n * g.a + 1 := (hr.cards (by omega)).1
  have hb : B.card = g.k * g.k * g.d := (hr.cards (Nat.sub_le _ _)).2.trans (by omega)
  have h₀ : x₀ < g.size := hx.trans_le (Nat.le_add_right _ _)
  have far (x) (hx' : x ∈ A) (y) (hy : y ∈ B) : g.gap x y = true ∨ g.gap y x = true := by
    obtain ⟨h₁, h₂⟩ := mem_pre.mp hx'
    obtain ⟨h₃, h₄⟩ := mem_post.mp hy
    exact hf x h₁ y h₃ (by unfold bound cut; omega)
  refine g.recover_sets ha hb ?_ (fun _ hy => (mem_post.mp hy).1) hk
  intro x hx' y hy
  have hm : x₀ ∈ A := mem_pre.mpr ⟨h₀, by omega⟩
  have hy' := (g.gap_iff.mp ((far x₀ hm y hy).resolve_right fun h =>
    hx.not_ge (g.gap_iff.mp h).2.1)).2.1
  exact (far x hx' y hy).resolve_right fun h => hy'.not_gt (g.gap_iff.mp h).1

private theorem recover_rank {r : ℕ → ℕ} (hr : Ranking g.size r) (hf : g.Far r)
    (hk : 0 < g.k) : g.hasClique := by
  have hn : 1 ≤ g.size := Nat.zero_lt_of_lt g.cut_lt
  have first {f : ℕ → ℕ} (h : Ranking g.size f) : ∃ i < g.size, f i = 0 := by
    have hpos : 0 < (pre g.size f 1).card := by rw [(h.cards hn).1]; decide
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    obtain ⟨hi, hi'⟩ := mem_pre.mp hi
    exact ⟨i, hi, by omega⟩
  obtain ⟨x, hx, hx'⟩ := first hr
  by_cases hl : x < g.left
  · exact g.recover_order hr hf hk hl hx'
  have hf' : g.Far (fun i => g.size - 1 - r i) := by
    intro i hi j hj hdist
    dsimp only at hdist
    have := hr.lt i hi
    have := hr.lt j hj
    exact (hf j hj i hi (by omega)).symm
  obtain ⟨y, hy, hy'⟩ := first hr.flip
  have hpos : 0 < g.cut := Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos hk hk) g.d_pos)
  have hdist : r x + g.bound < r y := by
    unfold bound
    have := g.cut_lt
    omega
  have hgap := (hf x hx y hy hdist).resolve_left fun e => hl (g.gap_iff.mp e).1
  exact g.recover_order hr.flip hf' hk (g.gap_iff.mp hgap).1 hy'

private theorem recover (h : BandwidthFeasible g.target) : g.hasClique := by
  by_cases hk : g.k = 0
  · exact ⟨∅, by simp [hk], by simp⟩
  obtain ⟨l, hp, he⟩ := h
  have far (x y : ℕ) (hxy : x < y) (hy : y < g.size)
      (hd : g.bound < Nat.dist (l.idxOf x) (l.idxOf y)) : g.gap x y = true := by
    by_contra hn
    exact hd.not_ge (he (x, y) (g.mem.mpr ⟨hxy, hy, by simpa using hn⟩))
  apply g.recover_rank (Ranking.of_perm hp) _ (Nat.pos_of_ne_zero hk)
  intro x hx y hy hd
  dsimp only at hd
  rcases lt_trichotomy x y with h' | rfl | h'
  · exact .inl (far x y h' hy (by unfold Nat.dist; omega))
  · omega
  · exact .inr (far y x h' hx (by unfold Nat.dist; omega))

end Gadget

private def tallyStep (field : Bool) (q : Option Bool) (b : Bool) : Option Bool × Word :=
  (if b then q else if q = some false then some true else none,
    if b && decide (q = some field) then [false] else [])

private def tally (field : Bool) : Word → Word :=
  scan (tallyStep field) (fun _ => []) (some false)

private theorem tally_length (field : Bool) (k n : ℕ) (bits : Word) :
    (tally field (encodeKG k n bits)).length = if field then n else k := by
  have h₀ : scan (tallyStep field) (fun _ => []) none bits = [] := by
    induction bits with
    | nil => rfl
    | cons b l ih => cases b <;> exact ih
  have h₁ : (scan (tallyStep field) (fun _ => []) (some true)
      (List.replicate n true ++ false :: bits)).length = if field then n else 0 := by
    induction n with
    | zero =>
      change (scan (tallyStep field) (fun _ => []) none bits).length = _
      rw [h₀]
      simp
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append]
      cases field
      · exact ih
      · exact congrArg Nat.succ ih
  unfold tally encodeKG
  induction k with
  | zero => exact h₁
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    cases field
    · exact congrArg Nat.succ ih
    · exact ih

private def input (x : Word) : Gadget :=
  ⟨(tally true x).length, (tally false x).length, firstFrame (afterFrame (cliqueToDensest x))⟩

private def convertGraph (x : Word) := bitEncode (input x).target

private theorem polyPairNat {a b : Word → ℕ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun x => (a x, b x) :=
  polyDecode (polyPack (ha.comp polyEncode) (hb.comp polyEncode))

private theorem polyEq {a b : Word → ℕ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun x => decide (a x = b x) := by
  simpa only [Function.comp_def, BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat]
    using polyNatEq (ha.comp polyEncode) (hb.comp polyEncode)

private theorem polyGap {g : Word → Gadget} {x y : Word → ℕ}
    (hn : IsPolyTime fun w => (g w).n) (he : IsPolyTime fun w => (g w).es)
    (hp : IsPolyTime fun w => (g w).p) (hc : IsPolyTime fun w => (g w).copies)
    (ha : IsPolyTime fun w => (g w).a) (hd : IsPolyTime fun w => (g w).d)
    (hl : IsPolyTime fun w => (g w).left) (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun w => (g w).gap (x w) (y w) := by
  have ho := (polyPairNat hy hl).comp isPolyTime_natSub
  have hq := (polyPairNat ho hd).comp isPolyTime_natDiv
  have hu := (polyPairNat hq hp).comp isPolyTime_natDiv
  have hv := (polyPairNat hq hp).comp isPolyTime_natMod
  have ht := (polyPairNat ho hd).comp isPolyTime_natMod
  have hi := (polyPairNat hx ha).comp isPolyTime_natDiv
  have hpair : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    IsPolyTime.combine (· && ·)
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))
  have hmem := polyAnyF hpair ((polyPairNat hu hv).comp polyEncode) he
  have hgood := IsPolyTime.combine (· && ·) (IsPolyTime.combine (· && ·)
    ((polyPairNat hu hn).comp isPolyTime_natLt) ((polyPairNat hv hn).comp isPolyTime_natLt))
    (IsPolyTime.combine (· || ·) ((polyPairNat hv hu).comp isPolyTime_natLe) hmem)
  have hvalid := IsPolyTime.combine (· || ·) ((polyPairNat ht hc).comp isPolyTime_natLt) hgood
  have hside := IsPolyTime.combine (· && ·) ((polyPairNat hx hl).comp isPolyTime_natLt)
    ((polyPairNat hl hy).comp isPolyTime_natLe)
  exact IsPolyTime.combine (· && ·) (IsPolyTime.combine (· && ·) hside hvalid)
    (polyNotB (IsPolyTime.combine (· || ·) (polyEq hi hu) (polyEq hi hv)))

private def emit (g : Gadget) (x y : ℕ) :=
  if decide (x < y) && !g.gap x y then delimit (bitEncode (x, y)) else []

private theorem wire (g : Gadget) : bitEncode g.edges =
    (List.range g.size).flatMap fun x => (List.range g.size).flatMap (emit g x) := by
  have h (l : List (ℕ × ℕ)) :
      bitEncode (l.filter fun e => decide (e.1 < e.2) && !g.gap e.1 e.2) =
        l.flatMap fun e => emit g e.1 e.2 := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      rw [List.filter_cons, List.flatMap_cons]
      unfold emit at *
      split
      · exact congrArg (fun z => delimit (bitEncode e) ++ z) ih
      · exact ih
  rw [Gadget.edges, h]
  simp only [SProd.sprod, List.product, List.flatMap_assoc, List.flatMap_map]

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  have hn : PolyCount fun w => (input w).n := PolyCount.length (f := tally true) (polyScan _ _ _)
  have hk : PolyCount fun w => (input w).k := PolyCount.length (f := tally false) (polyScan _ _ _)
  have he := isPolyTime_cliqueToDensest.comp (polyAfterFrame.comp polyFirstFrame)
  have hp := (hn.add hk).add (PolyCount.const 1)
  have hc := hk.mul hk
  have ha := ((PolyCount.const 2).mul hk).mul hc
  have hd := hc.add (PolyCount.const 1)
  have hl := hp.mul ha
  have hs := hl.add ((hp.mul hp).mul hd)
  have hcut := (hn.mul ha).add (hc.mul hd)
  have hb := (polyPairNat (polyDecode hs.binary)
    (polyDecode (hcut.add (PolyCount.const 1)).binary)).comp isPolyTime_natSub
  have hedges : IsPolyTime fun w => bitEncode (input w).edges := by
    simp_rw [wire]
    apply polyFlatMapRange hs
    apply polyFlatMapRange (n := fun w => (input (afterFrame w)).size) (polyAfterFrame.comp hs)
    have hw := polyAfterFrame.comp polyAfterFrame
    have hx := polyDecode (PolyCount.length (polyAfterFrame.comp polyFirstFrame)).binary
    have hy := polyDecode (PolyCount.length polyFirstFrame).binary
    have hgap := polyGap (g := input ∘ afterFrame ∘ afterFrame)
      (hw.comp (polyDecode hn.binary)) (hw.comp he) (hw.comp (polyDecode hp.binary))
      (hw.comp (polyDecode hc.binary)) (hw.comp (polyDecode ha.binary))
      (hw.comp (polyDecode hd.binary)) (hw.comp (polyDecode hl.binary)) hx hy
    have htest := IsPolyTime.combine (· && ·) ((polyPairNat hx hy).comp isPolyTime_natLt)
      (polyNotB hgap)
    exact polyIte htest (((polyPairNat hx hy).comp polyEncode).comp polyDelimit) (polyConst [])
  exact polyPack hs.binary (polyPack hedges (hb.comp polyEncode))

private theorem clique_iff (k n : ℕ) (bits : Word) (hb : bits.length = (pairs n).length) :
    cliqueDec (encodeKG k n bits) = true ↔ (input (encodeKG k n bits)).hasClique := by
  have he : firstFrame (afterFrame (cliqueToDensest (encodeKG k n bits))) =
      bitEncode (edgesOfBits n bits) := by
    simp only [cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte]
    change firstFrame (afterFrame (delimit (bitEncode n) ++
      (delimit (bitEncode (edgesOfBits n bits)) ++ bitEncode (k, k.choose 2)))) = _
    simp
  have hm (i j : ℕ) : inListRaw (bitEncode (edgesOfBits n bits)) (bitEncode (i, j)) = true ↔
      (i, j) ∈ edgesOfBits n bits := by
    rw [inListRaw, anyF_decode (Q := fun e => decide ((i, j) = e))
      (bitDecode_bitEncode (edgesOfBits n bits)) (fun _ _ hf =>
        pairEqRaw_eq (bitDecode_bitEncode (i, j)) hf)]
    simp
  rw [cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb, exists_natClique_iff]
  simp only [input, tally_length, he, Bool.false_eq_true, ↓reduceIte, Gadget.hasClique,
    Gadget.good, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hm]
  constructor
  · rintro ⟨s, hs, hc, ha⟩
    refine ⟨s, hc, fun i hi j hj => ⟨⟨hs _ hi, hs _ hj⟩, ?_⟩⟩
    exact or_iff_not_imp_left.mpr fun h => (mem_edges hb (not_le.mp h) (hs _ hj)).mpr
      (ha i hi j hj (not_le.mp h))
  · rintro ⟨s, hc, h⟩
    refine ⟨s, fun i hi => (h i hi i hi).1.1, hc, fun i hi j hj hij => ?_⟩
    exact (mem_edges hb hij (h i hi j hj).1.2).mp ((h i hi j hj).2.resolve_left hij.not_ge)

private theorem convertGraph_correct (k n : ℕ) (bits : Word) (hb : bits.length = (pairs n).length) :
    cliqueDec (encodeKG k n bits) = bandwidthDec (convertGraph (encodeKG k n bits)) := by
  apply Bool.eq_iff_iff.mpr
  rw [clique_iff k n bits hb, convertGraph, bandwidthDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, and_iff_right (Gadget.wf _)]
  exact ⟨Gadget.build _, Gadget.recover _⟩

/-- **SAT reduces to BANDWIDTH.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), BANDWIDTH; C. H. Papadimitriou, "The NP-completeness of the bandwidth
minimization problem" (1976). -/
public theorem satDec_polyManyOneRed_bandwidth :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec bandwidthDec := by
  refine ⟨convertGraph ∘ reduceClique, isPolyTime_reduceClique.comp polyConvertGraph, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, reduceClique]
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact convertGraph_correct 1 0 [] rfl
  | some φ =>
    exact convertGraph_correct φ.length (occs φ).length (cliqueBits φ) (by simp [cliqueBits])

end MetaMathlibExt.Complexity.NPComplete.Bandwidth
