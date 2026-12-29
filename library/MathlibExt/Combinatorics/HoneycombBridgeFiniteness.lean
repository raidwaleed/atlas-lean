/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/HoneycombBridgeFiniteness.lean`, lines 51–62
(`openai/math` at `3344da59991ed94f9ba711217b29c1d760badfa6`).
Original copyright notice: no holder stated in the source file or `lean/LICENSE`.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
The six conjuncts use the ATLAS bridge model, and the proposition is stated directly.
-/

module

public import MathlibExt.Combinatorics.HoneycombBridge
import MathlibExt.Combinatorics.HoneycombSAW.ConnectiveConstant

/-!
# Summability of critical honeycomb bridge lengths in a strip and corridor

For each positive strip height, the critical weights and length-weighted
critical weights are summable on both classes: all bridges and those in the
logarithmic corridor. Each normalized first-moment series uses the mass of
its own class and ordinary totalized real division, also when that mass is zero.

By induction on height, `Combinatorics.HoneycombSAW.bridge_bound` gives summability
of the critical weights of all self-avoiding strip walks from the origin. Cutting a
bridge at a marked vertex reduces the first moment to a subseries of the product of
two such sums, with a correction for the shared vertex.

## References

* OpenAI, *Polynomial vacuum representations and bridge mass for honeycomb walks*,
  September 26, 2026. See the solution, `finite_bridge_sums`.
-/

namespace Combinatorics.HoneycombBridge

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant
open HoneycombSAW

/-! ### Cutting an arbitrary strip walk at the last down-vertex of the top row -/

/-- Include the empty walk so that either piece of a cut may be empty. -/
private abbrev StripWalk (h : ℕ) :=
  {l : List HoneycombVertex // IsSAWList l ∧ l.head?.getD origin = origin ∧
    ∀ v ∈ l, 0 ≤ v.y ∧ v.y < (h : ℤ)}

private def topDown (h : ℕ) (v : HoneycombVertex) : Prop := v.y = h ∧ v.side = true

/-- A top up-vertex has just one neighbor other than top down-vertices. -/
private lemma step_below {h : ℕ} {u v : HoneycombVertex} (hy : u.y = h)
    (hs : u.side = false) (ha : Adjacent u v) (hn : ¬ topDown h v) : v = step u 2 := by
  obtain ⟨d, rfl⟩ := ha
  fin_cases d <;> simp [step, hs, topDown, hy] at hn ⊢

/-- In the part avoiding top down-vertices, a top up-vertex can only occur at the
end: otherwise both its neighbors would coincide. At the origin it cannot step down. -/
private lemma below_dropLast {h : ℕ} {l : List HoneycombVertex} (hs : IsSAWList l)
    (hi : ∀ v ∈ l, 0 ≤ v.y ∧ v.y < (↑h + 1 : ℤ)) (hn : ∀ v ∈ l, ¬ topDown h v)
    (hf : ∀ v ∈ l.head?, v = origin ∨ v.side = true) : ∀ v ∈ l.dropLast, v.y < h := by
  rcases List.eq_nil_or_concat' l with rfl | ⟨s, a, rfl⟩
  · simp
  rw [List.dropLast_concat]
  intro v hv
  obtain ⟨p, t, rfl⟩ := List.mem_iff_append.mp hv
  rw [List.append_assoc, List.cons_append] at hs hi hn hf
  obtain ⟨w, r, hw⟩ : ∃ w r, t ++ [a] = w :: r := by cases t <;> simp
  rw [hw] at hs hi hn hf
  have hv' : v ∈ p ++ v :: w :: r := by simp
  have hw' : w ∈ p ++ v :: w :: r := by simp
  by_contra! hge
  have hy : v.y = h := by have := hi v hv'; omega
  have hvf : v.side = false := Bool.eq_false_iff.mpr fun e ↦ hn v hv' ⟨hy, e⟩
  have he := step_below hy hvf (List.isChain_append_cons_cons.mp hs.2).2.1 (hn w hw')
  rcases List.eq_nil_or_concat' p with rfl | ⟨q, u, rfl⟩
  · have ho := (hf v rfl).resolve_right (by simp [hvf])
    have := (hi w hw').1
    rw [he, ho] at this
    norm_num [step, origin] at this
  · have hc := hs.2
    rw [List.append_assoc, List.singleton_append] at hc
    have hu : u ∈ q ++ [u] := by simp
    have hu' := List.mem_append_left (v :: w :: r) hu
    have eu := step_below hy hvf (List.isChain_append_cons_cons.mp hc).2.1.symm (hn u hu')
    exact (List.nodup_append.mp hs.1).2.2 u hu w (by simp) (eu.trans he.symm)

private def bridgePart {h : ℕ} : Unit ⊕ BridgePath h → List HoneycombVertex :=
  Sum.elim (fun _ ↦ []) BridgePath.vertices

private lemma last_bridge {h : ℕ} (w : StripWalk (h + 1)) :
    ∃ (b : Unit ⊕ BridgePath (h + 1)) (r : List HoneycombVertex),
      w.val = bridgePart b ++ r ∧ ∀ v ∈ r, ¬ topDown h v := by
  classical
  obtain ⟨l, ⟨hs, hc⟩, ho, hi⟩ := w
  dsimp only
  cases e : l.reverse.find? (fun v ↦ decide (topDown h v)) with
  | none =>
    refine ⟨.inl (), l, rfl, ?_⟩
    simpa using List.find?_eq_none.mp e
  | some u =>
    obtain ⟨hu, t, p, he, hn⟩ := List.find?_eq_some_iff_append.mp e
    have eq : l = (p.reverse ++ [u]) ++ t.reverse := by
      simpa [List.reverse_cons] using congrArg List.reverse he
    subst l
    have hp : p.reverse ++ [u] ≠ [] := by simp
    rw [List.head?_append_of_ne_nil _ hp] at ho
    have ho' : (p.reverse ++ [u]).head? = some origin := by
      rw [List.head?_eq_some_head hp] at ho ⊢
      exact congrArg some ho
    have ht : ∃ i : ℤ, (p.reverse ++ [u]).getLast? = some ⟨i, (↑(h + 1 : ℕ) : ℤ) - 1, true⟩ := by
      obtain ⟨hy, hb⟩ := of_decide_eq_true hu
      exact ⟨u.x, by simp [← hb, ← hy]⟩
    refine ⟨.inr ⟨_, hs.of_append_left, hc.left_of_append, ho', ht,
      fun v hv ↦ hi v (List.mem_append_left _ hv)⟩, t.reverse, rfl, ?_⟩
    simpa using hn

/-- Append an optional step, starting with the origin if the list is empty. -/
private def extend (p : List HoneycombVertex) (d : Option (Fin 3)) : List HoneycombVertex :=
  p ++ d.toList.map (fun i ↦ p.getLast?.elim origin (step · i))

private def center (p : List HoneycombVertex) : HoneycombVertex :=
  p.getLast?.elim origin (step · 2)

/-- After the bridge, keep one extra step to the adjacent top up-vertex if present.
The remaining walk then starts either at the origin or one row below the top. -/
private lemma cut_strip {h : ℕ} (w : StripWalk (h + 1)) :
    ∃ (b : Unit ⊕ BridgePath (h + 1)) (d : Option (Fin 3)) (r : List HoneycombVertex),
      let p := extend (bridgePart b) d
      w.val = p ++ r ∧ (∀ v ∈ r, ¬ topDown h v) ∧
        ∀ v ∈ r.head?, v = center p ∧ (v = origin ∨ v.y = (h : ℤ) - 1 ∧ v.side = true) := by
  obtain ⟨b, t, e, hn⟩ := last_bridge w
  rcases b with _ | b
  · refine ⟨.inl (), none, t, e, hn, ?_⟩
    intro v hv
    have ho := w.property.2.1
    rw [e] at ho
    change t.head?.getD origin = origin at ho
    rw [Option.mem_def.mp hv] at ho
    exact ⟨ho, Or.inl ho⟩
  change w.val = b.vertices ++ t at e
  cases t with
  | nil => exact ⟨.inr b, none, [], by simpa [extend, bridgePart] using e, hn, by simp⟩
  | cons u r =>
    obtain ⟨x, hx⟩ := b.terminal
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hx
    have hc := w.property.1.2
    rw [e] at hc
    obtain ⟨d, hd⟩ := (List.isChain_append.mp hc).2.2 _ hx u rfl
    have hu := (w.property.2.2 u (by rw [e]; simp)).2
    have hut : u.y = h ∧ u.side = false := by
      rw [← hd] at hu ⊢
      fin_cases d <;> simp [step] at hu ⊢
    have ep : extend (bridgePart (.inr b)) (some d) = b.vertices ++ [u] := by
      simp [extend, bridgePart, hx, hd]
    refine ⟨.inr b, some d, r, ?_⟩
    dsimp only
    rw [ep, List.append_assoc, List.singleton_append]
    refine ⟨e, fun v hv ↦ hn _ (List.mem_cons_of_mem _ hv), ?_⟩
    intro v hv
    have ha := (List.isChain_cons.mp hc.right_of_append).1 v hv
    have he := step_below hut.1 hut.2 ha (hn v (List.mem_cons_of_mem _ (List.mem_of_head? hv)))
    simp [center, he, step, hut.1, hut.2]

/-- Rebase at the origin or a down-vertex of the top row. In the latter case
recentering reflects the strip and swaps the two sides. -/
private def stripRebase {h : ℕ} (l : List HoneycombVertex) (hs : IsSAWList l)
    (hi : ∀ v ∈ l, 0 ≤ v.y ∧ v.y < (h : ℤ))
    (hc : ∀ c ∈ l.head?, c = origin ∨ c.y = (h : ℤ) - 1 ∧ c.side = true) : StripWalk h := by
  refine ⟨rebase l, isSAWList_rebase hs, ?_, ?_⟩
  · rcases eq_or_ne l [] with rfl | hn
    · rfl
    · rw [head?_rebase hn]; rfl
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    have := hi v hv
    cases e : l.head? with
    | none => simpa [recenter, origin] using this
    | some c =>
      rcases hc c e with rfl | ⟨hy, hb⟩
      · simpa [recenter, origin] using this
      · simp [recenter, hb, hy]; omega

private lemma restore_last {p r : List HoneycombVertex} (hc : (p ++ r).IsChain Adjacent)
    (ho : (p ++ r).head?.getD origin = origin) :
    ∃ d, extend (p ++ r.dropLast) d = p ++ r := by
  rcases List.eq_nil_or_concat' r with rfl | ⟨s, v, rfl⟩
  · exact ⟨none, by simp [extend]⟩
  rw [List.dropLast_concat, ← List.append_assoc]
  rw [← List.append_assoc] at hc ho
  cases e : (p ++ s).getLast? with
  | none =>
    have he : p ++ s = [] := by simpa [and_comm] using e
    rw [he] at ho ⊢
    change v = origin at ho
    exact ⟨some 0, by simp [extend, ho]⟩
  | some u =>
    obtain ⟨d, hd⟩ := (List.isChain_append.mp hc).2.2 u e v rfl
    exact ⟨some d, by simp only [extend, Option.toList_some, List.map_singleton, e,
      Option.elim_some, hd]⟩

-- The last direction also records a possible final return to the top from below.
private abbrev StripCode (h : ℕ) :=
  (Unit ⊕ BridgePath (h + 1)) × StripWalk h × Option (Fin 3) × Option (Fin 3)

private def decode {h : ℕ} (a : StripCode h) : List HoneycombVertex :=
  let p := extend (bridgePart a.1) a.2.2.1
  extend (p ++ a.2.1.val.map (recenter (center p))) a.2.2.2

private lemma strip_cut_decode {h : ℕ} (w : StripWalk (h + 1)) :
    ∃ a : StripCode h, decode a = w.val := by
  obtain ⟨b, d, r, e, hn, hf⟩ := cut_strip w
  let p := extend (bridgePart b) d
  obtain ⟨⟨hs, hc⟩, ho, hi⟩ := w.property
  rw [e] at hs hc ho hi
  have hr : IsSAWList r := ⟨hs.of_append_right, hc.right_of_append⟩
  have hir := fun v hv ↦ hi v (List.mem_append_right p hv)
  rw [Nat.cast_add, Nat.cast_one] at hir
  have hy := below_dropLast hr hir hn fun v hv ↦ (hf v hv).2.imp_right And.right
  have hstart : ∀ v ∈ r.dropLast.head?, v = center p ∧
      (v = origin ∨ v.y = (h : ℤ) - 1 ∧ v.side = true) := by
    rw [List.head?_dropLast]
    split
    · exact hf
    · simp
  let t : StripWalk h := stripRebase r.dropLast
    ⟨hr.1.sublist (List.dropLast_sublist _), hr.2.dropLast⟩
    (fun v hv ↦ ⟨(hir v (List.mem_of_mem_dropLast hv)).1, hy v hv⟩)
    (fun v hv ↦ (hstart v hv).2)
  have ht : t.val.map (recenter (center p)) = r.dropLast := by
    change (rebase r.dropLast).map _ = _
    unfold rebase
    cases he : r.dropLast.head? with
    | none => simp [show r.dropLast = [] by simpa using he]
    | some c =>
      obtain ⟨heq, hc'⟩ := hstart c he
      rw [← heq, List.map_map]
      have hid : recenter c ∘ recenter c = id := by
        funext v
        rcases hc' with rfl | ⟨_, hb⟩
        · simp [recenter, origin]
        · simp [recenter, hb]
      rw [Option.getD_some, hid, List.map_id]
  obtain ⟨f, hlast⟩ := restore_last hc ho
  refine ⟨(b, t, d, f), ?_⟩
  change extend (p ++ t.val.map (recenter (center p))) f = _
  rw [ht, hlast, e]

private lemma strip_walk_summable (h : ℕ) :
    Summable (fun w : StripWalk h ↦ criticalActivity ^ w.val.length) := by
  induction h with
  | zero =>
    have empty (w : StripWalk 0) : w.val = [] := by
      by_contra hn
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hn
      have := w.property.2.2 v hv
      omega
    let : Subsingleton (StripWalk 0) := ⟨fun w t ↦ Subtype.ext ((empty w).trans (empty t).symm)⟩
    exact Summable.of_finite
  | succ h ih =>
    have hb : Summable (fun b : Unit ⊕ BridgePath (h + 1) ↦
        criticalActivity ^ (bridgePart b).length) :=
      Summable.sum _ Summable.of_finite (bridge_bound (Nat.succ_pos h)).1
    have hd : Summable (fun d : Option (Fin 3) × Option (Fin 3) ↦
        criticalActivity ^ (d.1.toList.length + d.2.toList.length)) := Summable.of_finite
    have hz := criticalActivity_pos.le
    have hs : Summable (fun a : StripCode h ↦ criticalActivity ^ (decode a).length) := by
      refine (hb.mul_of_nonneg (ih.mul_of_nonneg hd (fun _ ↦ pow_nonneg hz _)
        (fun _ ↦ pow_nonneg hz _)) (fun _ ↦ pow_nonneg hz _)
        (fun _ ↦ mul_nonneg (pow_nonneg hz _) (pow_nonneg hz _))).congr ?_
      intro a
      simp only [decode, extend, List.length_append, List.length_map, ← pow_add]
      congr 1
      omega
    choose code hcode using (strip_cut_decode (h := h))
    have hinj : Function.Injective code := by
      intro a b e
      exact Subtype.ext (by rw [← hcode a, ← hcode b, e])
    exact (hs.comp_injective hinj).congr fun w ↦ by simp only [Function.comp_apply, hcode]

/-! ### Counting a bridge once for each choice of a marked vertex -/

private abbrev MarkedBridge (h : ℕ) := Σ p : BridgePath h, Fin p.vertices.length

/-- Both pieces contain the marked vertex. Read the second one backwards, reflecting
its starting down-vertex to the origin. -/
private def markCut {h : ℕ} (m : MarkedBridge h) : StripWalk h × StripWalk h := by
  let p := m.1
  let i := m.2.val
  refine (⟨p.vertices.take (i + 1), ⟨p.distinct.sublist (List.take_sublist ..),
    p.connected.take _⟩, by simp [List.head?_take, p.source],
    fun v hv ↦ p.inStrip v (List.mem_of_mem_take hv)⟩,
    stripRebase (p.vertices.drop i).reverse ?_ ?_ ?_)
  · exact ⟨List.nodup_reverse.mpr (p.distinct.sublist (List.drop_sublist ..)),
      List.isChain_reverse.mpr ((p.connected.drop i).imp fun _ _ ha ↦ ha.symm)⟩
  · exact fun v hv ↦ p.inStrip v (List.mem_of_mem_drop (List.mem_reverse.mp hv))
  · obtain ⟨x, hx⟩ := p.terminal
    rw [List.head?_reverse, List.getLast?_drop, ite_eq_right (not_le.mpr m.2.isLt), hx]
    simp

private lemma markCut_injective {h : ℕ} : Function.Injective (markCut (h := h)) := by
  rintro ⟨p, i⟩ ⟨q, j⟩ e
  have hp : p.vertices.take (i.val + 1) = q.vertices.take (j.val + 1) :=
    congrArg (fun z ↦ z.1.val) e
  have hr : rebase (p.vertices.drop i.val).reverse = rebase (q.vertices.drop j.val).reverse :=
    congrArg (fun z ↦ z.2.val) e
  have hij : i.val = j.val := by
    have := congrArg List.length hp
    rw [List.length_take, List.length_take] at this
    omega
  rw [← hij] at hp hr
  have hj : i.val < q.vertices.length := hij ▸ j.isLt
  have hm : (p.vertices.drop i.val).head? = (q.vertices.drop i.val).head? := by
    have eq := congrArg (fun l ↦ l[i.val]?) hp
    simpa [List.head?_drop, List.getElem?_take] using eq
  obtain ⟨x, hx⟩ := p.terminal
  obtain ⟨y, hy⟩ := q.terminal
  unfold rebase at hr
  rw [List.head?_reverse, List.head?_reverse, List.getLast?_drop, List.getLast?_drop,
    ite_eq_right (not_le.mpr i.isLt), ite_eq_right (not_le.mpr hj), hx, hy, Option.getD_some,
    Option.getD_some] at hr
  -- The last coordinates of the two pieces determine the terminal abscissa.
  have hxy : x = y := by
    have he := congrArg List.getLast? hr
    rw [List.getLast?_map, List.getLast?_map, List.getLast?_reverse, List.getLast?_reverse,
      hm, List.head?_drop, List.getElem?_eq_getElem hj] at he
    simpa [recenter] using he
  subst y
  have ht := List.reverse_inj.mp (List.map_injective_iff.mpr (recenter_injective _) hr)
  have hv : p.vertices = q.vertices := by
    have eq := congrArg (List.take i.val) hp
    simp only [List.take_take, min_eq_left (Nat.le_add_right _ _)] at eq
    rw [← List.take_append_drop i.val p.vertices, ← List.take_append_drop i.val q.vertices,
      eq, ht]
  have he : p = q := by cases p; cases q; cases hv; rfl
  subst q
  exact congrArg (Sigma.mk p) (Fin.ext hij)

private lemma lengthWeight_summable (h : ℕ) : Summable (lengthWeight (h := h)) := by
  have hs := strip_walk_summable h
  have hn : ∀ m : MarkedBridge h, 0 ≤ weight m.1 := fun _ ↦ pow_nonneg criticalActivity_pos.le _
  have hw : Summable (fun m : MarkedBridge h ↦ weight m.1) := by
    have hz := criticalActivity_pos.le
    have hp := hs.mul_of_nonneg hs (fun _ ↦ pow_nonneg hz _) (fun _ ↦ pow_nonneg hz _)
    refine ((hp.comp_injective markCut_injective).div_const criticalActivity).congr ?_
    rintro ⟨p, i⟩
    change criticalActivity ^ (p.vertices.take (i.val + 1)).length *
      criticalActivity ^ (rebase (p.vertices.drop i.val).reverse).length / criticalActivity =
        weight p
    rw [← pow_add, length_rebase, List.length_reverse, List.length_take, List.length_drop,
      show min (i.val + 1) p.vertices.length + (p.vertices.length - i.val) =
        p.vertices.length + 1 by omega, pow_succ, mul_div_cancel_right₀ _ criticalActivity_pos.ne']
    rfl
  refine ((summable_sigma_of_nonneg hn).mp hw).2.congr fun p ↦ ?_
  simp [tsum_fintype, lengthWeight]

/-- At each positive height, all six series of critical bridge weights and (unnormalized
or normalized) length moments are summable. The strip and corridor normalizations use
`stripMass h` and `corridorMass h`, respectively; no positive-mass hypothesis is needed. -/
public theorem finite_bridge_sums :
    ∀ h : ℕ, 1 ≤ h →
      Summable (weight (h := h)) ∧
      Summable (lengthWeight (h := h)) ∧
      Summable (fun p : BridgePath h ↦ lengthWeight p / stripMass h) ∧
      Summable (fun p : ConfinedBridgePath h ↦ weight p.val) ∧
      Summable (fun p : ConfinedBridgePath h ↦ lengthWeight p.val) ∧
      Summable (fun p : ConfinedBridgePath h ↦ lengthWeight p.val / corridorMass h) := by
  intro h hh
  have hw := (bridge_bound hh).1
  have hl := lengthWeight_summable h
  have hc := hl.subtype InLogCorridor
  exact ⟨hw, hl, hl.div_const _, hw.subtype InLogCorridor, hc, hc.div_const _⟩

end Combinatorics.HoneycombBridge
