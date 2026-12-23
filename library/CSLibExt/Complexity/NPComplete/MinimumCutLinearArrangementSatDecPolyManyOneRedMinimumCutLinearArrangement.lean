/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementMemNP
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.List.Nodup
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement

/-!
# SAT reduces to minimum cut linear arrangement

The reduction first encodes SAT as three-colorability. A maximum cut of the prescribed size
then selects a color at each vertex and enforces different colors at adjacent vertices.
After padding and taking the complement, the middle cut of a layout recovers this maximum
cut. Conversely, placing the padding between its two sides gives the required cutwidth.
-/

private def orderedPairs (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range n).product (List.range n)).filter fun e => decide (e.1 < e.2)

private theorem mem_orderedPairs {n : ℕ} {e : ℕ × ℕ} :
    e ∈ orderedPairs n ↔ e.1 < e.2 ∧ e.2 < n := by
  simp only [orderedPairs, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hm, hlt⟩
    exact ⟨hlt, List.mem_range.mp (List.mem_product.mp hm).2⟩
  · rintro ⟨hlt, hb⟩
    exact ⟨List.mem_product.mpr ⟨List.mem_range.mpr (hlt.trans hb), List.mem_range.mpr hb⟩, hlt⟩

private theorem orderedPairs_nodup (n : ℕ) : (orderedPairs n).Nodup :=
  (List.nodup_range.product List.nodup_range).filter _

private def crosses (side : ℕ → Bool) (e : ℕ × ℕ) : Bool :=
  side e.1 != side e.2

private def cutSize (es : List (ℕ × ℕ)) (side : ℕ → Bool) : ℕ :=
  (es.filter (crosses side)).length

private def before (perm : List ℕ) (t : ℕ) (v : ℕ) : Bool :=
  decide (perm.idxOf v < t)

private theorem cutSize_before (es : List (ℕ × ℕ)) (perm : List ℕ) (j : ℕ) :
    cutSize es (before perm (j + 1)) =
      (es.filter fun e => (perm.idxOf e.1 ≤ j ∧ j < perm.idxOf e.2) ∨
        (perm.idxOf e.2 ≤ j ∧ j < perm.idxOf e.1)).length := by
  unfold cutSize
  congr 1
  apply List.filter_congr
  intro e _
  simp only [crosses, before, Nat.lt_succ_iff, ← Nat.not_le]
  by_cases h : perm.idxOf e.1 ≤ j <;> by_cases h' : perm.idxOf e.2 ≤ j <;> simp [h, h']

private def ascending (e : ℕ × ℕ) : ℕ × ℕ :=
  if e.1 < e.2 then e else (e.2, e.1)

private theorem complete_cutSize {n t : ℕ} {perm : List ℕ}
    (hp : perm.Perm (List.range n)) (ht : t ≤ n) :
    cutSize (orderedPairs n) (before perm t) = t * (n - t) := by
  let s := before perm t
  let l := (List.range n).filter s
  let r := (List.range n).filter fun v => !(s v)
  have hl : ∀ v, v ∈ l ↔ v < n ∧ s v = true := by simp [l]
  have hr : ∀ v, v ∈ r ↔ v < n ∧ s v = false := by simp [r]
  have hpLen : perm.length = n := by simpa using hp.length_eq
  have hpNodup : perm.Nodup := hp.nodup_iff.mpr List.nodup_range
  have hlPerm : l.Perm (perm.take t) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hpNodup.take).mpr
    intro v
    rw [hl]
    by_cases hv : v ∈ perm
    · have hlt : v < n := List.mem_range.mp (hp.mem_iff.mp hv)
      simp [hlt, s, before, List.mem_take_iff_idxOf_lt hv]
    · have hlt : ¬v < n := fun h => hv (hp.mem_iff.mpr (List.mem_range.mpr h))
      exact ⟨fun h => (hlt h.1).elim, fun h => (hv (List.mem_of_mem_take h)).elim⟩
  have hlLen : l.length = t := by
    rw [hlPerm.length_eq, List.length_take, hpLen, min_eq_left ht]
  have hrLen : r.length = n - t := by
    have h := List.length_eq_length_filter_add (l := List.range n) s
    rw [List.length_range] at h
    change n = l.length + r.length at h
    omega
  have hnd : ((l.product r).map ascending).Nodup := by
    apply List.Nodup.map_on _ ((List.nodup_range.filter _).product (List.nodup_range.filter _))
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd
    obtain ⟨ha, hb⟩ := List.mem_product.mp hab
    obtain ⟨hc, hd⟩ := List.mem_product.mp hcd
    have hsa := (hl a).mp ha |>.2
    have hsb := (hr b).mp hb |>.2
    have hsc := (hl c).mp hc |>.2
    have hsd := (hr d).mp hd |>.2
    dsimp only [ascending]
    split <;> split <;> simp only [Prod.mk.injEq] <;> grind
  have hperm : ((orderedPairs n).filter (crosses s)).Perm ((l.product r).map ascending) := by
    apply (List.perm_ext_iff_of_nodup ((orderedPairs_nodup n).filter _) hnd).mpr
    rintro ⟨a, b⟩
    simp only [List.mem_filter, mem_orderedPairs, List.mem_map]
    constructor
    · rintro ⟨⟨hab, hbn⟩, hs⟩
      cases ha : s a <;> cases hb : s b
      · simp [crosses, ha, hb] at hs
      · exact ⟨(b, a), List.mem_product.mpr
          ⟨(hl b).mpr ⟨hbn, hb⟩, (hr a).mpr ⟨hab.trans hbn, ha⟩⟩,
          by simp [ascending, hab.not_gt]⟩
      · exact ⟨(a, b), List.mem_product.mpr
          ⟨(hl a).mpr ⟨hab.trans hbn, ha⟩, (hr b).mpr ⟨hbn, hb⟩⟩,
          by simp [ascending, hab]⟩
      · simp [crosses, ha, hb] at hs
    · rintro ⟨⟨c, d⟩, hcd, he⟩
      obtain ⟨hc, hd⟩ := List.mem_product.mp hcd
      obtain ⟨hcn, hs₁⟩ := (hl c).mp hc
      obtain ⟨hdn, hs₂⟩ := (hr d).mp hd
      have hne : c ≠ d := by rintro rfl; simp_all
      by_cases hcd : c < d
      · simp only [ascending, hcd, ite_true, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨⟨hcd, hdn⟩, by simp [crosses, hs₁, hs₂]⟩
      · simp only [ascending, hcd, ite_false, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨⟨by omega, hcn⟩, by simp [crosses, hs₁, hs₂]⟩
  calc
    _ = (l.product r).length := by
      simpa only [cutSize, s, List.length_map] using hperm.length_eq
    _ = l.length * r.length := List.length_product l r
    _ = _ := by rw [hlLen, hrLen]

private def keptEdges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (orderedPairs n).filter fun e => decide (e ∉ es)

private theorem cutSize_add {n : ℕ} {es : List (ℕ × ℕ)} (hd : es.Nodup)
    (hb : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (s : ℕ → Bool) :
    cutSize (keptEdges n es) s + cutSize es s = cutSize (orderedPairs n) s := by
  let all := (orderedPairs n).filter (crosses s)
  have hperm : (all.filter fun e => decide (e ∈ es)).Perm (es.filter (crosses s)) := by
    apply (List.perm_ext_iff_of_nodup
      (((orderedPairs_nodup n).filter _).filter _) (hd.filter _)).mpr
    intro e
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨mem_orderedPairs.mpr (hb e h.1), h.2⟩, h.1⟩⟩
  have hkept : (all.filter fun e => !decide (e ∈ es)) =
      (keptEdges n es).filter (crosses s) := by
    simp only [all, keptEdges, List.filter_filter]
    congr 1
    funext e
    simp only [decide_not]
    exact Bool.and_comm _ _
  have h := List.length_eq_length_filter_add (l := all) fun e => decide (e ∈ es)
  rw [hkept, hperm.length_eq] at h
  simpa only [cutSize, all, Nat.add_comm] using h.symm

private def paddedLayout (d : ℕ) (s : ℕ → Bool) : List ℕ :=
  ((List.range d).filter s) ++ List.range' d (3 * d) ++ ((List.range d).filter fun v => !(s v))

private theorem paddedLayout_perm (d : ℕ) (s : ℕ → Bool) :
    (paddedLayout d s).Perm (List.range (4 * d)) := by
  rw [show 4 * d = d + 3 * d by omega, List.range_add, ← List.range'_eq_map_range]
  let l := (List.range d).filter s
  let r := (List.range d).filter fun v => !(s v)
  let m := List.range' d (3 * d)
  have h := (List.filter_append_perm s (List.range d)).append_right m
  change ((l ++ r) ++ m).Perm (_ ++ _) at h
  rw [List.append_assoc] at h
  simpa only [paddedLayout, List.append_assoc] using
    ((List.perm_append_comm.append_left l : (l ++ (m ++ r)).Perm (l ++ (r ++ m))).trans h)

private theorem paddedLayout_before {d t v : ℕ} (s : ℕ → Bool)
    (ht₁ : d ≤ t) (ht₂ : t ≤ 3 * d) (hv : v < d) :
    before (paddedLayout d s) t v = s v := by
  let l := (List.range d).filter s
  let mid := List.range' d (3 * d)
  let r := (List.range d).filter fun v => !(s v)
  change decide ((l ++ mid ++ r).idxOf v < t) = s v
  cases hs : s v
  · have hnl : v ∉ l := by simp [l, hs]
    have hnm : v ∉ mid := by
      simp only [mid, List.mem_range', one_mul]
      omega
    rw [List.append_assoc, List.idxOf_append_of_notMem hnl, List.idxOf_append_of_notMem hnm]
    simp only [decide_eq_false_iff_not]
    have : mid.length = 3 * d := by simp [mid]
    omega
  · have hl : v ∈ l := by simp [l, hs, hv]
    rw [List.append_assoc, List.idxOf_append_of_mem hl, decide_eq_true_eq]
    exact (List.idxOf_lt_length_iff.mpr hl).trans_le ((List.length_filter_le _ _).trans
      (by simpa using ht₁))

private theorem product_le_square {d t : ℕ} (ht : t ≤ 4 * d) :
    t * (4 * d - t) ≤ (2 * d) ^ 2 := by
  have hsum := Nat.sub_add_cancel ht
  nlinarith [sq_nonneg ((t : ℤ) - 2 * d), show t * (4 * d - t) + t * t = t * (4 * d) by
    rw [← Nat.mul_add, hsum]]

private theorem product_add_square_le {d t : ℕ} (ht : t ≤ 4 * d)
    (he : t ≤ d ∨ 3 * d ≤ t) :
    t * (4 * d - t) + d ^ 2 ≤ (2 * d) ^ 2 := by
  have hsum := Nat.sub_add_cancel ht
  rcases he with he | he
  · let u := d - t
    have hu : u + t = d := Nat.sub_add_cancel he
    have hh : 4 * d - t = 3 * d + u := by omega
    rw [hh]
    calc
      t * (3 * d + u) + d ^ 2 ≤ t * (3 * d + u) + (d + u) ^ 2 := by
        gcongr; omega
      _ = (2 * d) ^ 2 := by rw [← hu]; ring
  · have he' : 4 * d - t ≤ d := by omega
    let u := d - (4 * d - t)
    have hu : u + (4 * d - t) = d := Nat.sub_add_cancel he'
    have hh : t = 3 * d + u := by omega
    calc
      t * (4 * d - t) + d ^ 2 ≤ t * (4 * d - t) + (d + u) ^ 2 := by
        gcongr; omega
      _ = (2 * d) ^ 2 := by
        generalize 4 * d - t = r at hu ⊢
        rw [hh, ← hu]
        ring

private def paddedComplement (d k : ℕ) (es : List (ℕ × ℕ)) : MinimumCutLinearArrangementInstance :=
  (4 * d, keptEdges (4 * d) es, (2 * d) ^ 2 - k)

private theorem paddedComplement_wellFormed {d k : ℕ} (hd : 0 < d) (hk : k ≤ d ^ 2)
    (es : List (ℕ × ℕ)) : WellFormed (paddedComplement d k es) := by
  have horient : ∀ e ∈ keptEdges (4 * d) es, e.1 < e.2 ∧ e.2 < 4 * d :=
    fun _ he => mem_orderedPairs.mp (List.mem_filter.mp he).1
  refine ⟨⟨(orderedPairs_nodup _).filter _, fun e he => ?_⟩, ?_⟩
  · obtain ⟨hlt, hbound⟩ := horient e he
    exact ⟨hlt.trans hbound, hbound, hlt.ne, fun hr => hlt.not_gt (horient _ hr).1⟩
  · change 0 < (2 * d) ^ 2 - k
    have : 0 < d ^ 2 := by positivity
    have : (2 * d) ^ 2 = 4 * d ^ 2 := by ring
    omega

private theorem paddedComplement_feasible {d k : ℕ} {es : List (ℕ × ℕ)}
    (hd : 0 < d) (hk : k ≤ d ^ 2)
    (hnd : es.Nodup) (hb : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < d) :
    MinimumCutLinearArrangementFeasible (paddedComplement d k es) ↔
      ∃ side : ℕ → Bool, k ≤ cutSize es side := by
  have hwide : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < 4 * d :=
    fun e he => ⟨(hb e he).1, by have := (hb e he).2; omega⟩
  have hk' : k ≤ (2 * d) ^ 2 := by
    calc
      k ≤ d ^ 2 := hk
      _ ≤ (2 * d) ^ 2 := by gcongr; omega
  constructor
  · rintro ⟨perm, hp, hcuts⟩
    have h := hcuts (2 * d - 1) (by change 2 * d - 1 + 1 < 4 * d; omega)
    change perm.Perm (List.range (4 * d)) at hp
    rw [← cutSize_before, show 2 * d - 1 + 1 = 2 * d by omega] at h
    refine ⟨before perm (2 * d), ?_⟩
    have hadd := cutSize_add hnd hwide (before perm (2 * d))
    rw [complete_cutSize hp (by omega), show 4 * d - 2 * d = 2 * d by omega,
      ← pow_two] at hadd
    change cutSize (keptEdges (4 * d) es) (before perm (2 * d)) ≤ (2 * d) ^ 2 - k at h
    omega
  · rintro ⟨s, hs⟩
    let p := paddedLayout d s
    have hp := paddedLayout_perm d s
    refine ⟨p, hp, fun j hj => ?_⟩
    change j + 1 < 4 * d at hj
    rw [← cutSize_before]
    change cutSize (keptEdges (4 * d) es) (before p (j + 1)) ≤ (2 * d) ^ 2 - k
    have hadd := cutSize_add hnd hwide (before p (j + 1))
    rw [complete_cutSize hp (by omega)] at hadd
    by_cases hmid : d ≤ j + 1 ∧ j + 1 ≤ 3 * d
    · have hs' : cutSize es (before p (j + 1)) = cutSize es s := by
        unfold cutSize
        congr 1
        apply List.filter_congr
        intro e he
        obtain ⟨h₁, h₂⟩ := hb e he
        simp only [crosses, p, paddedLayout_before s hmid.1 hmid.2 (h₁.trans h₂),
          paddedLayout_before s hmid.1 hmid.2 h₂]
      rw [hs'] at hadd
      have h := product_le_square (le_of_lt hj)
      omega
    · have h := product_add_square_le (le_of_lt hj) (by omega)
      omega

open Cslib.Complexity.Karp

private def colorNode (v : ℕ) (c : Fin 3) : ℕ :=
  1 + 3 * v + c

private def vertexEdges (v : ℕ) : List (ℕ × ℕ) :=
  let a := colorNode v 0
  let b := colorNode v 1
  let c := colorNode v 2
  [(0, a), (0, b), (0, c), (a, b), (a, c), (b, c)]

private def portBase (n i : ℕ) (c : Fin 3) : ℕ :=
  1 + 3 * n + 12 * i + 4 * c

private def portEdges (n i : ℕ) (c : Fin 3) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  let a := colorNode e.1 c
  let b := colorNode e.2 c
  let p := portBase n i c
  [(a, p + 2), (p, p + 2), (b, p + 3), (p + 1, p + 3), (p, p + 1), (0, p), (0, p + 1)]

private def sourceEdge (es : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ :=
  es[i]?.getD (0, 0)

private def portBlocks (n : ℕ) (es : List (ℕ × ℕ)) (i : ℕ) : List (ℕ × ℕ) :=
  (List.finRange 3).flatMap fun c => portEdges n i c (sourceEdge es i)

private def deletedEdges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range n).flatMap vertexEdges ++ (List.range es.length).flatMap (portBlocks n es)

private def graphSize (n m : ℕ) : ℕ := 1 + 3 * n + 12 * m

private def goalCut (n m : ℕ) : ℕ := 4 * n + 18 * m

private theorem sourceEdge_mem {es : List (ℕ × ℕ)} {i : ℕ} (hi : i < es.length) :
    sourceEdge es i ∈ es := by
  simp [sourceEdge, List.getElem?_eq_getElem hi]

private theorem vertex_bounds {v : ℕ} {e : ℕ × ℕ} (he : e ∈ vertexEdges v) :
    e.1 < e.2 ∧ 1 + 3 * v ≤ e.2 ∧ e.2 < 1 + 3 * (v + 1) := by
  simp only [vertexEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [colorNode] <;> omega

private theorem port_bounds {n i : ℕ} {c : Fin 3} {e f : ℕ × ℕ}
    (hu : e.1 < n) (hv : e.2 < n) (hf : f ∈ portEdges n i c e) :
    f.1 < f.2 ∧ portBase n i c ≤ f.2 ∧ f.2 < portBase n i c + 4 := by
  simp only [portEdges, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [colorNode, portBase] <;> omega

private theorem port_nodup {n i : ℕ} (c : Fin 3) {e : ℕ × ℕ} (hu : e.1 < n) (_hv : e.2 < n) :
    (portEdges n i c e).Nodup := by
  simp only [portEdges, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    Prod.mk.injEq, or_false, and_true, not_false_eq_true, colorNode, portBase]
  omega

private theorem deletedEdges_good {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (deletedEdges n es).Nodup ∧ ∀ e ∈ deletedEdges n es, e.1 < e.2 ∧
      e.2 < graphSize n es.length := by
  have hport (i : ℕ) (hi : i < es.length) := hb _ (sourceEdge_mem hi)
  have hportIndex {i : ℕ} {f : ℕ × ℕ} (hi : i ∈ List.range es.length)
      (hf : f ∈ portBlocks n es i) :
      f.1 < f.2 ∧ 1 + 3 * n + 12 * i ≤ f.2 ∧ f.2 < 1 + 3 * n + 12 * (i + 1) := by
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hf
    have hi' := hport i (List.mem_range.mp hi)
    obtain ⟨ho, hl, hr⟩ := port_bounds hi'.1 hi'.2 hc
    unfold portBase at hl hr
    exact ⟨ho, by omega, by omega⟩
  constructor
  · unfold deletedEdges
    refine List.nodup_append.mpr ⟨List.nodup_flatMap.mpr ⟨?_, ?_⟩,
      List.nodup_flatMap.mpr ⟨?_, ?_⟩, ?_⟩
    · intro v _
      simp only [vertexEdges, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        Prod.mk.injEq, or_false, and_true, not_false_eq_true, colorNode]
      norm_num
      omega
    · apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro u v _ _ huv f hu hv
      have hu' := (vertex_bounds hu).2
      have hv' := (vertex_bounds hv).2
      omega
    · intro i hi
      have hi' := hport i (List.mem_range.mp hi)
      refine List.nodup_flatMap.mpr ⟨fun c _ => port_nodup c hi'.1 hi'.2, ?_⟩
      apply List.Pairwise.imp _ (List.nodup_finRange 3)
      intro c c' hcc f hf hg
      have hf' := (port_bounds hi'.1 hi'.2 hf).2
      have hg' := (port_bounds hi'.1 hi'.2 hg).2
      have hne : (c : ℕ) ≠ c' := fun h => hcc (Fin.ext h)
      unfold portBase at hf' hg'
      omega
    · apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i j hi hj hij f hf hg
      have hf' := hportIndex hi hf
      have hg' := hportIndex hj hg
      omega
    · intro f hf g hg hfg
      subst g
      obtain ⟨v, hv, hf⟩ := List.mem_flatMap.mp hf
      obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
      have h₁ := List.mem_range.mp hv
      have h₂ := (vertex_bounds hf).2.2
      have h₃ := (hportIndex hi hg).2.1
      omega
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨v, hv, hve⟩ := List.mem_flatMap.mp he
      have h := List.mem_range.mp hv
      obtain ⟨ho, _, h₂⟩ := vertex_bounds hve
      exact ⟨ho, by unfold graphSize; omega⟩
    · obtain ⟨i, hi, hie⟩ := List.mem_flatMap.mp he
      have h := List.mem_range.mp hi
      obtain ⟨ho, _, h₂⟩ := hportIndex hi hie
      exact ⟨ho, by unfold graphSize; omega⟩

private def score (bs : List Bool) : ℕ := (bs.filter id).length

private theorem cutSize_eq_score (es : List (ℕ × ℕ)) (s : ℕ → Bool) :
    cutSize es s = score (es.map (crosses s)) := by
  simp [cutSize, score, ← List.countP_eq_length_filter, List.countP_map]

private def vertexScore (p : Bool) (f : Fin 3 → Bool) : ℕ :=
  score [p != f 0, p != f 1, p != f 2, f 0 != f 1, f 0 != f 2, f 1 != f 2]

private theorem vertex_score_table :
    ∀ (p : Bool) (f : Fin 3 → Bool), vertexScore p f ≤ 4 ∧
      (vertexScore p f = 4 ↔ ∃ c : Fin 3, ∀ b : Fin 3, f b = p ↔ b = c) := by
  decide

private theorem vertex_score (s : ℕ → Bool) (v : ℕ) :
    cutSize (vertexEdges v) s ≤ 4 ∧
      (cutSize (vertexEdges v) s = 4 ↔
        ∃ c : Fin 3, ∀ b : Fin 3, s (colorNode v b) = s 0 ↔ b = c) := by
  rw [cutSize_eq_score]
  exact vertex_score_table (s 0) (s ∘ colorNode v)

private def portScore (z a b p q r s : Bool) : ℕ :=
  score [a != r, p != r, b != s, q != s, p != q, z != p, z != q]

private theorem port_score_table :
    ∀ z a b p q r s : Bool, portScore z a b p q r s ≤ 6 ∧
      (portScore z a b p q r s = 6 → ¬(a = z ∧ b = z)) ∧
      (p = a → q = b → r = !a → s = !b → ¬(a = z ∧ b = z) →
        portScore z a b p q r s = 6) := by
  decide

private theorem port_score (s : ℕ → Bool) (n i : ℕ) (c : Fin 3) (e : ℕ × ℕ) :
    let z := s 0
    let a := s (colorNode e.1 c)
    let b := s (colorNode e.2 c)
    let p := portBase n i c
    cutSize (portEdges n i c e) s ≤ 6 ∧
      (cutSize (portEdges n i c e) s = 6 → ¬(a = z ∧ b = z)) ∧
      (s p = a → s (p + 1) = b → s (p + 2) = !a → s (p + 3) = !b →
        ¬(a = z ∧ b = z) → cutSize (portEdges n i c e) s = 6) := by
  dsimp only
  rw [cutSize_eq_score]
  exact port_score_table (s 0) (s (colorNode e.1 c)) (s (colorNode e.2 c))
    (s (portBase n i c)) (s (portBase n i c + 1)) (s (portBase n i c + 2))
    (s (portBase n i c + 3))

private theorem cutSize_append (s : ℕ → Bool) (es fs : List (ℕ × ℕ)) :
    cutSize (es ++ fs) s = cutSize es s + cutSize fs s := by
  simp [cutSize]

private theorem block_scores {α : Type} (xs : List α) (edges : α → List (ℕ × ℕ))
    (s : ℕ → Bool) (b : ℕ) (hb : ∀ x ∈ xs, cutSize (edges x) s ≤ b) :
    cutSize (xs.flatMap edges) s ≤ b * xs.length ∧
      (cutSize (xs.flatMap edges) s = b * xs.length ↔ ∀ x ∈ xs, cutSize (edges x) s = b) := by
  induction xs with
  | nil => simp [cutSize]
  | cons x xs ih =>
    obtain ⟨hrest, heq⟩ := ih fun y hy => hb y (List.mem_cons_of_mem _ hy)
    have hx := hb x (List.mem_cons_self ..)
    simp only [List.flatMap_cons, cutSize_append, List.length_cons, Nat.mul_succ,
      List.forall_mem_cons]
    constructor
    · omega
    · constructor
      · intro h
        exact ⟨by omega, heq.mp (by omega)⟩
      · rintro ⟨h₁, h₂⟩
        rw [h₁, heq.mpr h₂, Nat.add_comm]

private theorem deletedEdges_score {n : ℕ} {es : List (ℕ × ℕ)} (s : ℕ → Bool) :
    cutSize (deletedEdges n es) s ≤ goalCut n es.length ∧
      (cutSize (deletedEdges n es) s = goalCut n es.length ↔
        (∀ v < n, cutSize (vertexEdges v) s = 4) ∧
          ∀ i < es.length, ∀ c, cutSize (portEdges n i c (sourceEdge es i)) s = 6) := by
  have hport (i : ℕ) := block_scores (List.finRange 3)
    (fun c => portEdges n i c (sourceEdge es i)) s 6 (fun c _ => (port_score s n i c _).1)
  have h₁ := block_scores (List.range n) vertexEdges s 4 (fun v _ => (vertex_score s v).1)
  have h₂ := block_scores (List.range es.length) (portBlocks n es) s 18
    (fun i _ => by simpa [portBlocks] using (hport i).1)
  simp only [List.length_range, List.mem_range] at h₁ h₂
  have hloc (i : ℕ) : cutSize (portBlocks n es i) s = 18 ↔
      ∀ c, cutSize (portEdges n i c (sourceEdge es i)) s = 6 := by
    simpa [portBlocks] using (hport i).2
  simp only [deletedEdges, cutSize_append, goalCut]
  constructor
  · omega
  · constructor
    · intro h
      exact ⟨h₁.2.mp (by omega), fun i hi => (hloc i).mp (h₂.2.mp (by omega) i hi)⟩
    · rintro ⟨hv, hi⟩
      rw [h₁.2.mpr hv, h₂.2.mpr (fun i h => (hloc i).mpr (hi i h))]

private def colorSide (f : ℕ → Fin 3) (v : ℕ) (c : Fin 3) : Bool :=
  decide (c ≠ f v)

private def extendedSide (n : ℕ) (es : List (ℕ × ℕ)) (f : ℕ → Fin 3) (v : ℕ) : Bool :=
  if v = 0 then false
  else if v < 1 + 3 * n then
    colorSide f ((v - 1) / 3) ⟨(v - 1) % 3, by omega⟩
  else
    let w := v - (1 + 3 * n)
    let e := sourceEdge es (w / 12)
    let c : Fin 3 := ⟨w % 12 / 4, by omega⟩
    match w % 4 with
    | 0 => colorSide f e.1 c
    | 1 => colorSide f e.2 c
    | 2 => !(colorSide f e.1 c)
    | _ => !(colorSide f e.2 c)

private theorem extendedSide_color {n v : ℕ} {es : List (ℕ × ℕ)} (f : ℕ → Fin 3)
    (hv : v < n) (c : Fin 3) :
    extendedSide n es f (colorNode v c) = colorSide f v c := by
  have hz : colorNode v c ≠ 0 := by unfold colorNode; omega
  have hlt : colorNode v c < 1 + 3 * n := by unfold colorNode; omega
  simp only [extendedSide, hz, hlt, ite_false, ite_true]
  have hd : (colorNode v c - 1) / 3 = v := by unfold colorNode; omega
  have hm : (colorNode v c - 1) % 3 = (c : ℕ) := by unfold colorNode; omega
  rw [hd, show (⟨_, _⟩ : Fin 3) = c from Fin.ext hm]

private theorem extendedSide_port (n i : ℕ) (es : List (ℕ × ℕ)) (f : ℕ → Fin 3)
    (c : Fin 3) (j : Fin 4) :
    extendedSide n es f (portBase n i c + j) =
      match j.val with
      | 0 => colorSide f (sourceEdge es i).1 c
      | 1 => colorSide f (sourceEdge es i).2 c
      | 2 => !(colorSide f (sourceEdge es i).1 c)
      | _ => !(colorSide f (sourceEdge es i).2 c) := by
  have hz : portBase n i c + j.val ≠ 0 := by unfold portBase; omega
  have hlt : ¬portBase n i c + j.val < 1 + 3 * n := by unfold portBase; omega
  simp only [extendedSide, hz, hlt, ite_false]
  let w := portBase n i c + j.val - (1 + 3 * n)
  have hd : w / 12 = i := by unfold w portBase; omega
  have hm : w % 12 / 4 = c.val := by unfold w portBase; omega
  have hj : w % 4 = j.val := by unfold w portBase; omega
  change _ = _
  rw [show (portBase n i c + j.val - (1 + 3 * n)) % 4 = j.val from hj,
    show (portBase n i c + j.val - (1 + 3 * n)) / 12 = i from hd,
    show (⟨_, _⟩ : Fin 3) = c from Fin.ext hm]

private theorem has_cut_iff_colProper {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (∃ s, goalCut n es.length ≤ cutSize (deletedEdges n es) s) ↔ ∃ f, ColProper f es := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨hbound, hscore⟩ := deletedEdges_score (n := n) (es := es) s
    obtain ⟨hv, hports⟩ := hscore.mp (le_antisymm hbound hs)
    have hex (v : ℕ) (h : v < n) := (vertex_score s v).2.mp (hv v h)
    let f (v : ℕ) : Fin 3 := if h : v < n then (hex v h).choose else 0
    have hf (v : ℕ) (h : v < n) : s (colorNode v (f v)) = s 0 := by
      exact ((hex v h).choose_spec (f v)).mpr (by simp [f, h])
    refine ⟨f, fun e he h => ?_⟩
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp he
    have hget : sourceEdge es i = e := by simpa [sourceEdge, List.getElem?_eq_getElem hi] using heq
    have hbad := (port_score s n i (f e.1) (sourceEdge es i)).2.1 (hports i hi (f e.1))
    rw [hget] at hbad
    exact hbad ⟨hf e.1 (hb e he).1, h ▸ hf e.2 (hb e he).2⟩
  · rintro ⟨f, hf⟩
    let s := extendedSide n es f
    have hz : s 0 = false := by simp [s, extendedSide]
    have hcol (v : ℕ) (hv : v < n) (c : Fin 3) : s (colorNode v c) = s 0 ↔ c = f v := by
      rw [hz, show s (colorNode v c) = colorSide f v c from extendedSide_color f hv c]
      simp [colorSide]
    refine ⟨s, ((deletedEdges_score s).2.mpr ⟨fun v hv =>
      (vertex_score s v).2.mpr ⟨f v, fun c => hcol v hv c⟩, ?_⟩).ge⟩
    intro i hi c
    let e := sourceEdge es i
    let p := portBase n i c
    have he := sourceEdge_mem hi
    obtain ⟨hu, hv⟩ := hb e he
    have hp (j : Fin 4) := extendedSide_port n i es f c j
    have ha : s (colorNode e.1 c) = colorSide f e.1 c := extendedSide_color f hu c
    have hb' : s (colorNode e.2 c) = colorSide f e.2 c := extendedSide_color f hv c
    have h₀ : s p = s (colorNode e.1 c) := by rw [ha]; exact hp 0
    have h₁ : s (p + 1) = s (colorNode e.2 c) := by rw [hb']; exact hp 1
    have h₂ : s (p + 2) = !(s (colorNode e.1 c)) := by rw [ha]; exact hp 2
    have h₃ : s (p + 3) = !(s (colorNode e.2 c)) := by rw [hb']; exact hp 3
    exact (port_score s n i c e).2.2 h₀ h₁ h₂ h₃ fun h =>
      hf e he (((hcol e.1 hu c).mp h.1).symm.trans ((hcol e.2 hv c).mp h.2))

private def target (n : ℕ) (es : List (ℕ × ℕ)) : MinimumCutLinearArrangementInstance :=
  paddedComplement (graphSize n es.length) (goalCut n es.length) (deletedEdges n es)

private theorem target_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = minimumCutLinearArrangementDec
      (MetaMathlibExt.BitstringEncoding.bitEncode (target n es)) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n :=
    fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  obtain ⟨hnd, hbounds⟩ := deletedEdges_good hr
  have hd : 0 < graphSize n es.length := by simp [graphSize]
  have hk : goalCut n es.length ≤ graphSize n es.length ^ 2 := by
    unfold goalCut graphSize
    nlinarith
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr,
    colorable_iff_exists_colProper hb]
  simp only [minimumCutLinearArrangementDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq, target, paddedComplement_wellFormed hd hk, true_and,
    paddedComplement_feasible hd hk hnd hbounds, has_cut_iff_colProper hr]

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding Computability
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open PolynomialEncoding.FrameLoop PolynomialEncoding.FrameMap PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

private theorem polyIdentity : IsPolyTime (id : List Bool → List Bool) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyLengthNat : IsPolyTime (fun w : List Bool => encodeNat w.length) := by
  let p : Polynomial ℕ := Polynomial.C 710 * Polynomial.X + Polynomial.C 306
  refine Host.isPolyTime_reduction (c := UnaryNat.component false)
    (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
    (start := .emit .hv) (done := .done) (Equiv.refl Bool) _ p rfl ?_
  intro w
  let initial := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
    (w.map fun _ => EmitSS.U)
  have hc : initial .A = MetaMathlibExt.TM2Program.cnt EmitSS.U w.length := by
    simp [initial, MetaMathlibExt.TM2Program.cnt]
  obtain ⟨v, output, hrun, houtput, _⟩ := UnaryNat.run_raw w.length [] false initial hc
    (by simp [initial]) (by simp [initial]) (by simp [initial]) (by simp [initial])
  refine ⟨v, output, ?_, ?_⟩
  · simpa only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] using hrun
  · simpa using houtput

-- The third frame reserves space for future output. Shortening the counter frees enough
-- space for the next block, so each iteration can keep the total state length nonincreasing.
private noncomputable def depot (p : Polynomial ℕ) (todo context output : List Bool) : List Bool :=
  delimit todo ++ (delimit context ++
    (delimit (List.replicate ((Polynomial.X * p).eval (delimit todo ++ context).length) false)
      ++ output))

private def remaining (w : List Bool) : List Bool := firstFrame w
private def saved (w : List Bool) : List Bool := firstFrame (afterFrame w)
private def assembled (w : List Bool) : List Bool := afterFrame (afterFrame (afterFrame w))

private noncomputable def extend (p : Polynomial ℕ) (f : List Bool → ℕ → List Bool)
    (w : List Bool) : List Bool :=
  let todo := (remaining w).tail
  depot p todo (saved w) (f (saved w) todo.length ++ assembled w)

private noncomputable def tick (p : Polynomial ℕ) (f : List Bool → ℕ → List Bool)
    (w : List Bool) : List Bool :=
  if (remaining w).isEmpty then w
  else if (extend p f w).length ≤ w.length then extend p f w else []

private theorem depot_steps (p : Polynomial ℕ) (f : List Bool → ℕ → List Bool)
    (context : List Bool) (hcost : ∀ todo : List Bool, (f context todo.length).length ≤
      p.eval (delimit todo ++ context).length)
    (todo acc : List Bool) (fuel : ℕ) (hfuel : todo.length ≤ fuel) :
    (tick p f)^[fuel] (depot p todo context acc) =
      depot p [] context ((List.range todo.length).flatMap (f context) ++ acc) := by
  induction fuel generalizing todo acc with
  | zero =>
    have : todo = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hfuel)
    simp [this]
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    cases todo with
    | nil =>
      have h : tick p f (depot p [] context acc) = depot p [] context acc := by
        simp [tick, depot, remaining]
      rw [h, ih [] acc (by simp)]
    | cons b todo =>
      have hnext :
          extend p f (depot p (b :: todo) context acc) =
            depot p todo context (f context todo.length ++ acc) := by
        simp [extend, remaining, saved, assembled, depot]
      let m := (delimit todo ++ context).length
      have hm : (delimit (b :: todo) ++ context).length = m + 2 := by
        simp [m, length_delimit]
        omega
      have hc := hcost todo
      change (f context todo.length).length ≤ p.eval m at hc
      have hmono := MetaMathlibExt.TM2Composition.eval_mono p (show m ≤ m + 2 by omega)
      have hpay : m * p.eval m + (f context todo.length).length ≤ (m + 2) * p.eval (m + 2) := by
        calc
          _ ≤ m * p.eval (m + 2) + p.eval (m + 2) :=
            Nat.add_le_add (Nat.mul_le_mul_left m hmono) (hc.trans hmono)
          _ ≤ _ := by rw [Nat.add_mul]; omega
      have hfit : (extend p f (depot p (b :: todo) context acc)).length ≤
          (depot p (b :: todo) context acc).length := by
        rw [hnext]
        simp only [depot, List.length_append, length_delimit, List.length_replicate,
          List.length_cons, Polynomial.eval_mul, Polynomial.eval_X] at hm ⊢
        change _ ≤ _ at hpay
        unfold m at hpay hm
        simp only [List.length_append, length_delimit] at hpay hm
        rw [hm]
        omega
      rw [tick, ite_eq_right (by simp [remaining, depot]), ite_eq_left hfit, hnext,
        ih todo _ (by simpa using hfuel)]
      simp [List.range_succ, List.append_assoc]

-- Visit the indices in descending order and prepend each block to obtain ascending output order.
private theorem polyEnumerate (f : List Bool → ℕ → List Bool)
    (hf : ∀ {c u : List Bool → List Bool}, IsPolyTime c → IsPolyTime u →
      IsPolyTime fun w => f (c w) (u w).length)
    {c u : List Bool → List Bool} (hc : IsPolyTime c) (hu : IsPolyTime u) :
    IsPolyTime fun w => (List.range (u w).length).flatMap (f (c w)) := by
  obtain ⟨p, hp⟩ := IsPolyTime.length_bound (hf polyAfterFrame polyFirstFrame)
  have hcost (ctx todo : List Bool) :
      (f ctx todo.length).length ≤ p.eval (delimit todo ++ ctx).length := by
    simpa using hp (delimit todo ++ ctx)
  have hd {u c a : List Bool → List Bool} (hu : IsPolyTime u)
      (hc : IsPolyTime c) (ha : IsPolyTime a) :
      IsPolyTime fun w => depot p (u w) (c w) (a w) := by
    have hsize := (polyPack hu hc).comp (polySize (Polynomial.X * p))
    simpa only [depot, Function.comp_def] using polyPack hu (polyPack hc (polyPack hsize ha))
  have hremaining : IsPolyTime remaining := polyFirstFrame
  have hsaved : IsPolyTime saved := polyAfterFrame.comp polyFirstFrame
  have hassembled : IsPolyTime assembled := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have ht := hremaining.comp polyTail
  have hextend : IsPolyTime (extend p f) :=
    hd ht hsaved (polyAppend (hf hsaved ht) hassembled)
  have htest : IsPolyTime (fun w => decide ((extend p f w).length ≤ w.length)) :=
    (polyPair polyIdentity hextend).comp polyLengthLe
  have htick : IsPolyTime (tick p f) := by
    unfold tick
    simpa only [decide_eq_true_eq, Function.comp_def, id_eq] using
      polyIte (hremaining.comp polyIsEmpty) polyIdentity (polyIte htest hextend (polyConst []))
  have hlen (w : List Bool) : (tick p f w).length ≤ w.length := by
    unfold tick
    split_ifs <;> simp_all
  have hloop := IsPolyTime.iterate htick 0 fun w => by
    rw [length_bitEncode_bits, length_bitEncode_bits, Nat.add_zero]
    exact Nat.mul_le_mul_left 3 (hlen w)
  have h := ((hd hu hc (polyConst [])).comp hloop).comp hassembled
  convert h using 2 with w
  simp only [Function.comp_apply]
  rw [depot_steps p f _ (hcost _) _ _ _ (by
    simp only [length_bitEncode_bits, depot, List.length_append, length_delimit]
    omega)]
  simp [assembled, depot]

private def unaryWord (n : ℕ) : List Bool := List.replicate n true

private def unaryEdge (e : ℕ × ℕ) : List Bool :=
  delimit (unaryWord e.1) ++ unaryWord e.2

private def reframeStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (0, [true, true])
  | 0, false => (1, [false])
  | 1, true => (1, [true, true, true, true])
  | 1, false => (2, [true, false])
  | _, true => (2, [true, true])
  | _, false => (1, [false])

private def reframe : List Bool → List Bool :=
  scan reframeStep (fun _ => []) 0

private theorem reframe_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    reframe (encodeE n es) =
      delimit (unaryWord n) ++ (es.map fun e => delimit (unaryEdge e)).flatten := by
  have hheader (k : ℕ) (w : List Bool) :
      scan reframeStep (fun _ => []) 0 (unaryWord k ++ false :: w) =
        delimit (unaryWord k) ++ scan reframeStep (fun _ => []) 1 w := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simpa [unaryWord, List.replicate_succ, scan, reframeStep, delimit] using ih
  have hright (k : ℕ) (w : List Bool) :
      scan reframeStep (fun _ => []) 2 (unaryWord k ++ false :: w) =
        delimit (unaryWord k) ++ scan reframeStep (fun _ => []) 1 w := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simpa [unaryWord, List.replicate_succ, scan, reframeStep, delimit] using ih
  have hpair (a b : ℕ) (w : List Bool) :
      scan reframeStep (fun _ => []) 1 (unaryWord a ++ false :: (unaryWord b ++ false :: w)) =
        delimit (unaryEdge (a, b)) ++ scan reframeStep (fun _ => []) 1 w := by
    induction a with
    | zero =>
      simpa [unaryEdge, unaryWord, scan, reframeStep, delimit] using hright b w
    | succ a ih =>
      simpa [unaryEdge, unaryWord, List.replicate_succ, scan, reframeStep, delimit] using ih
  have hbody (es : List (ℕ × ℕ)) :
      scan reframeStep (fun _ => []) 1 (es.flatMap fun e =>
        unaryWord e.1 ++ false :: (unaryWord e.2 ++ [false])) =
        (es.map fun e => delimit (unaryEdge e)).flatten := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
        hpair, ih, List.map_cons, List.flatten_cons]
  unfold reframe encodeE
  rw [← hbody]
  exact hheader n _

private def verticesWord (x : List Bool) : List Bool := firstFrame (reframe x)
private def edgesWord (x : List Bool) : List Bool := afterFrame (reframe x)
private def edgesCount (x : List Bool) : List Bool := frameMarks (edgesWord x)

private theorem verticesWord_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    verticesWord (encodeE n es) = unaryWord n := by
  simp [verticesWord, reframe_encodeE]

private theorem edgesWord_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    edgesWord (encodeE n es) = (es.map fun e => delimit (unaryEdge e)).flatten := by
  simp [edgesWord, reframe_encodeE]

private theorem edgesCount_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    edgesCount (encodeE n es) = unaryWord es.length := by
  simpa only [edgesCount, edgesWord_encodeE, List.map_map, Function.comp_def, List.length_map,
    unaryWord] using frameMarks_frames (es.map unaryEdge)

private theorem polyReframe : IsPolyTime reframe := polyScan _ _ _
private theorem polyVerticesWord : IsPolyTime verticesWord := polyReframe.comp polyFirstFrame
private theorem polyEdgesWord : IsPolyTime edgesWord := polyReframe.comp polyAfterFrame
private theorem polyEdgesCount : IsPolyTime edgesCount :=
  polyEdgesWord.comp (polyScan _ _ _)

private def readIndexed (words : List Bool) (i : ℕ) : ℕ × ℕ :=
  let w := frameAt (encodeNat i) words
  ((firstFrame w).length, (afterFrame w).length)

private theorem readIndexed_encodeE {n i : ℕ} {es : List (ℕ × ℕ)} (hi : i < es.length) :
    readIndexed (edgesWord (encodeE n es)) i = sourceEdge es i := by
  have hframes : edgesWord (encodeE n es) = ((es.map unaryEdge).map delimit).flatten := by
    simp [edgesWord_encodeE, List.map_map, Function.comp_def]
  have hlookup : (es.map unaryEdge).getD i [] = unaryEdge es[i] := by
    simp [List.getD, List.getElem?_eq_getElem hi]
  simp only [readIndexed, hframes, frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat,
    hlookup, unaryEdge, firstFrame_delimit, afterFrame_delimit, unaryWord, List.length_replicate]
  simp [sourceEdge, List.getElem?_eq_getElem hi]

open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private def PolyNat (f : List Bool → ℕ) : Prop :=
  IsPolyTime fun w => encodeNat (f w)

private theorem PolyNat.const (a : ℕ) : PolyNat fun _ => a :=
  polyConst (encodeNat a)

private theorem PolyNat.length {f : List Bool → List Bool} (hf : IsPolyTime f) :
    PolyNat fun w => (f w).length :=
  hf.comp polyLengthNat

private theorem PolyNat.decode {f : List Bool → List Bool} (hf : IsPolyTime f) :
    PolyNat fun w => decodeNat (f w) := by
  simpa only [PolyNat, Function.comp_def, FramedCNF.normalizeNat_eq_encode_decode] using
    hf.comp FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

private theorem PolyNat.add {f g : List Bool → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    PolyNat fun w => f w + g w := by
  simpa [PolyNat] using polyEncodeAdd hf hg

private theorem PolyNat.mul {f g : List Bool → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    PolyNat fun w => f w * g w := by
  simpa [PolyNat] using polyEncodeMul hf hg

private theorem polyEdge {f g : List Bool → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    IsPolyTime fun w => bitEncode (f w, g w) :=
  polyPack hf hg

private theorem polyEdgeCons {f g : List Bool → ℕ} {r : List Bool → List (ℕ × ℕ)}
    (hf : PolyNat f) (hg : PolyNat g) (hr : IsPolyTime fun w => bitEncode (r w)) :
    IsPolyTime fun w => bitEncode ((f w, g w) :: r w) := by
  simpa only [bitEncode_eq_flatMap, List.flatMap_cons, Function.comp_apply] using
    polyAppend ((polyEdge hf hg).comp polyDelimit) hr

private theorem polyEncodeAppend {r t : List Bool → List (ℕ × ℕ)}
    (hr : IsPolyTime fun w => bitEncode (r w)) (ht : IsPolyTime fun w => bitEncode (t w)) :
    IsPolyTime fun w => bitEncode (r w ++ t w) := by
  simpa only [bitEncode_eq_flatMap, List.flatMap_append] using polyAppend hr ht

private theorem polyColorNode {f : List Bool → ℕ} (hf : PolyNat f) (c : Fin 3) :
    PolyNat fun w => colorNode (f w) c :=
  ((PolyNat.const 1).add ((PolyNat.const 3).mul hf)).add (PolyNat.const c)

private theorem polyVertexEdges {f : List Bool → ℕ} (hf : PolyNat f) :
    IsPolyTime fun w => bitEncode (vertexEdges (f w)) := by
  have h0 := PolyNat.const 0
  have ha := polyColorNode hf 0
  have hb := polyColorNode hf 1
  have hc := polyColorNode hf 2
  exact polyEdgeCons h0 ha (polyEdgeCons h0 hb (polyEdgeCons h0 hc
    (polyEdgeCons ha hb (polyEdgeCons ha hc (polyEdgeCons hb hc (polyConst []))))))

private theorem polyPortEdges {n i a b : List Bool → ℕ}
    (hn : PolyNat n) (hi : PolyNat i) (ha : PolyNat a) (hb : PolyNat b) (c : Fin 3) :
    IsPolyTime fun w => bitEncode (portEdges (n w) (i w) c (a w, b w)) := by
  have hp : PolyNat fun w => portBase (n w) (i w) c :=
    (((PolyNat.const 1).add ((PolyNat.const 3).mul hn)).add ((PolyNat.const 12).mul hi)).add
      (PolyNat.const (4 * (c : ℕ)))
  have h0 := PolyNat.const 0
  have hq := hp.add (PolyNat.const 1)
  have hr := hp.add (PolyNat.const 2)
  have hs := hp.add (PolyNat.const 3)
  exact polyEdgeCons (polyColorNode ha c) hr (polyEdgeCons hp hr
    (polyEdgeCons (polyColorNode hb c) hs (polyEdgeCons hq hs
      (polyEdgeCons hp hq (polyEdgeCons h0 hp (polyEdgeCons h0 hq (polyConst [])))))))

private def portOutput (ctx : List Bool) (i : ℕ) : List (ℕ × ℕ) :=
  let n := (firstFrame ctx).length
  let e := readIndexed (afterFrame ctx) i
  (List.finRange 3).flatMap fun c => portEdges n i c e

private theorem polyPortOutput {c u : List Bool → List Bool}
    (hc : IsPolyTime c) (hu : IsPolyTime u) :
    IsPolyTime fun w => bitEncode (portOutput (c w) (u w).length) := by
  have hi := PolyNat.length hu
  have hn := PolyNat.length (hc.comp polyFirstFrame)
  have he := polyFrameAt hi (hc.comp polyAfterFrame)
  have ha := PolyNat.length (he.comp polyFirstFrame)
  have hb := PolyNat.length (he.comp polyAfterFrame)
  simp only [portOutput, show List.finRange 3 = [0, 1, 2] by decide,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact polyEncodeAppend (polyPortEdges hn hi ha hb 0)
    (polyEncodeAppend (polyPortEdges hn hi ha hb 1) (polyPortEdges hn hi ha hb 2))

private def emitDeleted (x : List Bool) : List Bool :=
  ((List.range (verticesWord x).length).flatMap fun v => bitEncode (vertexEdges v)) ++
    ((List.range (edgesCount x).length).flatMap fun i => bitEncode (portOutput (reframe x) i))

private theorem polyEmitDeleted : IsPolyTime emitDeleted :=
  polyAppend
    (polyEnumerate (fun _ v => bitEncode (vertexEdges v))
      (fun _ h => polyVertexEdges (PolyNat.length h)) polyIdentity polyVerticesWord)
    (polyEnumerate (fun w i => bitEncode (portOutput w i)) polyPortOutput
      polyReframe polyEdgesCount)

private theorem emitDeleted_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    emitDeleted (encodeE n es) = bitEncode (deletedEdges n es) := by
  simp only [emitDeleted, deletedEdges, verticesWord_encodeE, edgesCount_encodeE, unaryWord,
    List.length_replicate, bitEncode_eq_flatMap, List.flatMap_append, List.flatMap_assoc]
  congr 1
  apply List.flatMap_congr
  intro i hi
  have he := readIndexed_encodeE (n := n) (List.mem_range.mp hi)
  simp only [edgesWord] at he
  rw [portOutput, ← verticesWord, verticesWord_encodeE, he]
  simp [portBlocks, unaryWord]

private def vertexTally (x : List Bool) : List Bool :=
  List.replicate (4 + 12 * (verticesWord x).length + 48 * (edgesCount x).length) false

private theorem polyVertexTally : IsPolyTime vertexTally := by
  have h₁ := polyVerticesWord.comp (polySize (Polynomial.C 4 + Polynomial.C 12 * Polynomial.X))
  have h₂ := polyEdgesCount.comp (polySize (Polynomial.C 48 * Polynomial.X))
  convert polyAppend h₁ h₂ using 2 with x
  simp only [vertexTally, Function.comp_apply, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X, ← List.replicate_add]

private def edgeEq (a b : List Bool) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))

private theorem polyEdgeEq :
    IsPolyTime (fun x => edgeEq (firstFrame x) (afterFrame x)) := by
  exact IsPolyTime.combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem edgeEq_bitEncode (a b : ℕ × ℕ) :
    edgeEq (bitEncode a) (bitEncode b) = decide (a = b) := by
  obtain ⟨a, c⟩ := a
  obtain ⟨b, d⟩ := b
  change edgeEq (delimit (encodeNat a) ++ encodeNat c)
    (delimit (encodeNat b) ++ encodeNat d) = _
  simp [edgeEq, Prod.mk.injEq, Bool.decide_and]

private theorem anyEdge (a : ℕ × ℕ) (es : List (ℕ × ℕ)) :
    anyF edgeEq (bitEncode a) (bitEncode es) = decide (a ∈ es) := by
  have h (es : List (ℕ × ℕ)) : es.any (fun e => decide (a = e)) = decide (a ∈ es) := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [ih, Bool.decide_or]
  change anyF edgeEq (bitEncode a) ((es.map bitEncode).map delimit).flatten = _
  simpa only [anyF, undelimitBlocks_flatten_delimit, List.any_map, Function.comp_def,
    edgeEq_bitEncode] using h es

private def emitCell (ctx : List Bool) (j : ℕ) : List Bool :=
  let i := decodeNat (firstFrame ctx)
  let e : ℕ × ℕ := (i, j)
  if decide (i < j) && !(anyF edgeEq (bitEncode e) (afterFrame ctx))
  then bitEncode [e] else []

private theorem polyEmitCell {c u : List Bool → List Bool}
    (hc : IsPolyTime c) (hu : IsPolyTime u) :
    IsPolyTime fun w => emitCell (c w) (u w).length := by
  have hi := PolyNat.decode (hc.comp polyFirstFrame)
  have hj := PolyNat.length hu
  have hlt : IsPolyTime fun w => decide (decodeNat (firstFrame (c w)) < (u w).length) := by
    simpa using polyNatLt (hc.comp polyFirstFrame) hj
  exact polyIte (IsPolyTime.combine Bool.and hlt (polyNotB (polyAnyF polyEdgeEq (polyEdge hi hj)
    (hc.comp polyAfterFrame)))) (polyEdgeCons hi hj (polyConst [])) (polyConst [])

private def emitRow (ctx : List Bool) (i : ℕ) : List Bool :=
  (List.range (firstFrame ctx).length).flatMap
    (emitCell (delimit (encodeNat i) ++ afterFrame ctx))

private theorem polyEmitRow {c u : List Bool → List Bool}
    (hc : IsPolyTime c) (hu : IsPolyTime u) :
    IsPolyTime fun w => emitRow (c w) (u w).length :=
  polyEnumerate emitCell polyEmitCell
    (polyPack (PolyNat.length hu) (hc.comp polyAfterFrame)) (hc.comp polyFirstFrame)

private def emitKept (x : List Bool) : List Bool :=
  (List.range (vertexTally x).length).flatMap
    (emitRow (delimit (vertexTally x) ++ emitDeleted x))

private theorem polyEmitKept : IsPolyTime emitKept :=
  polyEnumerate emitRow polyEmitRow (polyPack polyVertexTally polyEmitDeleted) polyVertexTally

private theorem emitKept_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    emitKept (encodeE n es) =
      bitEncode (keptEdges (4 * graphSize n es.length) (deletedEdges n es)) := by
  have ht : (vertexTally (encodeE n es)).length = 4 * graphSize n es.length := by
    simp [vertexTally, verticesWord_encodeE, edgesCount_encodeE, unaryWord, graphSize]
    omega
  let d := 4 * graphSize n es.length
  let es' := deletedEdges n es
  rw [emitKept, ht, emitDeleted_encodeE]
  simp only [keptEdges, orderedPairs, List.product, List.filter_flatMap, List.filter_map,
    bitEncode_eq_flatMap, List.flatMap_assoc, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  rw [emitRow, firstFrame_delimit, afterFrame_delimit, ht]
  rw [← bitEncode_eq_flatMap (deletedEdges n es)]
  change (List.range d).flatMap (emitCell (delimit (encodeNat i) ++ bitEncode es')) =
    (((List.range d).filter fun j => decide (i < j)).filter fun j => decide ((i, j) ∉ es')).flatMap
      fun j => delimit (bitEncode (i, j))
  have cell (j : ℕ) : emitCell (delimit (encodeNat i) ++ bitEncode es') j =
      if i < j ∧ (i, j) ∉ es' then delimit (bitEncode (i, j)) else [] := by
    simp only [emitCell, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, anyEdge]
    by_cases hlt : i < j <;> by_cases hmem : (i, j) ∈ es' <;>
      simp [hlt, hmem, bitEncode_eq_flatMap]
  generalize List.range d = js
  induction js with
  | nil => rfl
  | cons j js ih =>
    by_cases hlt : i < j <;> by_cases hmem : (i, j) ∈ es' <;> simp [cell, hlt, hmem, ih]

private def bound (n m : ℕ) : ℕ :=
  4 + 20 * n + 78 * m + 4 * (3 * n + 12 * m) * (3 * n + 12 * m)

private theorem bound_eq (n m : ℕ) :
    bound n m = (2 * graphSize n m) ^ 2 - goalCut n m := by
  suffices h : bound n m + goalCut n m = (2 * graphSize n m) ^ 2 by omega
  unfold bound goalCut graphSize
  ring

private theorem polyBound {n m : List Bool → ℕ} (hn : PolyNat n) (hm : PolyNat m) :
    PolyNat fun w => bound (n w) (m w) := by
  have h := ((PolyNat.const 3).mul hn).add ((PolyNat.const 12).mul hm)
  exact (((PolyNat.const 4).add ((PolyNat.const 20).mul hn)).add
    ((PolyNat.const 78).mul hm)).add (((PolyNat.const 4).mul h).mul h)

private def emitArrangement (x : List Bool) : List Bool :=
  delimit (encodeNat (vertexTally x).length) ++
    (delimit (emitKept x) ++ encodeNat (bound (verticesWord x).length (edgesCount x).length))

private theorem polyEmitArrangement : IsPolyTime emitArrangement :=
  polyPack (PolyNat.length polyVertexTally) (polyPack polyEmitKept
    (polyBound (PolyNat.length polyVerticesWord) (PolyNat.length polyEdgesCount)))

private theorem emitArrangement_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    emitArrangement (encodeE n es) = bitEncode (target n es) := by
  have ht : (vertexTally (encodeE n es)).length = 4 * graphSize n es.length := by
    simp [vertexTally, verticesWord_encodeE, edgesCount_encodeE, unaryWord, graphSize]
    omega
  simp only [emitArrangement, ht, emitKept_encodeE, verticesWord_encodeE, edgesCount_encodeE,
    unaryWord, List.length_replicate, bound_eq]
  rfl

/-- **SAT reduces to MINIMUM CUT LINEAR ARRANGEMENT.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT44] (Gavril 1977); Monien and
Sudborough (1988). -/
public theorem satDec_polyManyOneRed_minimumCutLinearArrangement :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumCutLinearArrangementDec := by
  refine ⟨emitArrangement ∘ reduceCol, isPolyTime_reduceCol.comp polyEmitArrangement, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, emitArrangement_encodeE]
  exact target_correct hb

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement
