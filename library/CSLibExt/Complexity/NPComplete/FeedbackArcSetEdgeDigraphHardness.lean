/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraphDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.FeedbackArcSetHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# A polynomial-time many-one reduction from SAT to FEEDBACK ARC SET on edge digraphs

This polynomial-time many-one reduction composes the polynomial-time many-one reduction from SAT to
FEEDBACK ARC SET with the following step. On decoding `(n, E, K)`, set `old(u) = n² + 2 + u` and
`mid(u, v) = u n + v`. Output vertex count `n² + 2 + n` and bound `min K |E| + 1`. Include both
arcs between `n²` and `n² + 1`. For each `(u, v)` with `u ≠ v` append `(old(u), mid(u, v))` and
`(mid(u, v), old(v))`; for `(u, u)` append a loop at `old(u)`. For well-formed inputs these are
subdivisions with distinct new middle vertices and a disjoint two-cycle. Loops, duplicates and
out-of-range endpoints still give malformed output. A decoding failure gives `(0, [], 0)`, rejected
since its bound is zero.

For a well-formed instance the new digraph is the line digraph of a digraph in which every old
vertex `u` is split into an arc from `u_in` to `u_out`, with an arc from `u_out` to `v_in` for each
arc `(u, v)`, plus a disjoint directed two-cycle and one isolated arc for each unused middle index.
In an ordering of the vertices, the path of an arc `(u, v)` has a backward arc if `v` comes before
`u`, and the new vertex can be placed so that otherwise it has none.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraph

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open FeedbackArcSet (FeedbackArcSetInstance FeedbackArcSetFeasible feedbackArcSetDec)
open FeedbackVertexSetEdgeDigraph (IsEdgeDigraph)

/-! ### Orderings and ranks -/

/-- A well-formed instance is feasible exactly when some function `r` on the vertices has at most
`K` arcs `(u, v)` with `r v ≤ r u`. -/
private theorem feasible_iff_rank {i : FeedbackArcSetInstance} (hw : FeedbackArcSet.WellFormed i) :
    FeedbackArcSetFeasible i ↔
      ∃ r : ℕ → ℕ, (i.2.1.filter fun e => decide (r e.2 ≤ r e.1)).length ≤ i.2.2 := by
  constructor
  · rintro ⟨ord, hp, h⟩
    refine ⟨fun v => ord.idxOf v, le_trans (le_of_eq ?_) h⟩
    congr 1
    refine List.filter_congr fun e he => ?_
    obtain ⟨h₁, h₂, h₃⟩ := hw.2 e he
    have hm : e.2 ∈ ord := hp.mem_iff.2 (List.mem_range.2 h₂)
    have : ord.idxOf e.2 ≠ ord.idxOf e.1 := fun h => h₃ ((List.idxOf_inj hm).1 h).symm
    rw [decide_eq_decide]
    exact ⟨fun h => lt_of_le_of_ne h this, le_of_lt⟩
  · rintro ⟨r, h⟩
    let le := fun a b => decide (r a ≤ r b)
    let ord := (List.range i.1).mergeSort le
    have hp : ord.Perm (List.range i.1) := List.mergeSort_perm _ _
    have ho : ord.Pairwise fun a b => r a ≤ r b := by
      simpa only [le, decide_eq_true_eq] using List.pairwise_mergeSort (le := le)
        (by simp only [le, decide_eq_true_eq]; exact fun _ _ _ => le_trans)
        (by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _)
        (List.range i.1)
    refine ⟨ord, hp, le_trans ?_ h⟩
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_mono_left fun e he hb => ?_
    obtain ⟨h₁, h₂, -⟩ := hw.2 e he
    have h := List.pairwise_iff_getElem.mp ho _ _
      (List.idxOf_lt_length_of_mem (hp.mem_iff.mpr (List.mem_range.mpr h₂)))
      (List.idxOf_lt_length_of_mem (hp.mem_iff.mpr (List.mem_range.mpr h₁))) (of_decide_eq_true hb)
    rw [List.getElem_idxOf, List.getElem_idxOf] at h
    exact decide_eq_true h

/-! ### The subdivided digraph -/

/-- The number of the old vertex `u` of a digraph with `n` vertices in the new digraph. -/
private def old (n u : ℕ) : ℕ := n * n + 2 + u

/-- The number of the new vertex of the arc `e` of a digraph with `n` vertices. -/
private def mid (n : ℕ) (e : ℕ × ℕ) : ℕ := e.1 * n + e.2

/-- The pairs emitted for `e`: a length-two path for distinct in-range ends, a loop for equal ends.
-/
private def path (n : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  if e.1 = e.2 then [(old n e.1, old n e.1)] else [(old n e.1, mid n e), (mid n e, old n e.2)]

private def target (i : FeedbackArcSetInstance) : FeedbackArcSetInstance :=
  (i.1 * i.1 + 2 + i.1, (i.1 * i.1, i.1 * i.1 + 1) :: (i.1 * i.1 + 1, i.1 * i.1) ::
    i.2.1.flatMap (path i.1), min i.2.2 i.2.1.length + 1)

private theorem mid_lt {n : ℕ} {e : ℕ × ℕ} (h₁ : e.1 < n) (h₂ : e.2 < n) : mid n e < n * n :=
  calc e.1 * n + e.2 < e.1 * n + n := by omega
    _ = (e.1 + 1) * n := by rw [Nat.add_mul, one_mul]
    _ ≤ n * n := Nat.mul_le_mul_right _ h₁

private theorem mid_div {n : ℕ} {e : ℕ × ℕ} (h₂ : e.2 < n) : (mid n e / n, mid n e % n) = e := by
  have hn : 0 < n := by omega
  refine Prod.ext ?_ ?_
  · simp only [mid]
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt h₂, add_zero]
  · simp only [mid]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h₂]

private theorem mem_target {i : FeedbackArcSetInstance} (hw : FeedbackArcSet.WellFormed i)
    {a b : ℕ} : (a, b) ∈ (target i).2.1 ↔
      (a = i.1 * i.1 ∧ b = i.1 * i.1 + 1) ∨ (a = i.1 * i.1 + 1 ∧ b = i.1 * i.1) ∨
      ∃ e ∈ i.2.1, (a = old i.1 e.1 ∧ b = mid i.1 e) ∨ (a = mid i.1 e ∧ b = old i.1 e.2) := by
  simp only [target, List.mem_cons, Prod.mk.injEq, List.mem_flatMap]
  refine or_congr_right (or_congr_right (exists_congr fun e => and_congr_right fun he => ?_))
  simp [path, (hw.2 e he).2.2]

private theorem target_wellFormed {i : FeedbackArcSetInstance} (hw : FeedbackArcSet.WellFormed i) :
    FeedbackArcSet.WellFormed (target i) := by
  have hM : ∀ e ∈ i.2.1, mid i.1 e < i.1 * i.1 := fun e he => mid_lt (hw.2 e he).1 (hw.2 e he).2.1
  constructor
  · simp only [target, List.nodup_cons, List.mem_cons, Prod.mk.injEq, List.mem_flatMap]
    have hp : ∀ a b, (∃ e ∈ i.2.1, (a, b) ∈ path i.1 e) → a < i.1 * i.1 ∨ b < i.1 * i.1 := by
      rintro a b ⟨e, he, h⟩
      have := hM e he
      simp only [path, (hw.2 e he).2.2, ite_false, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at h
      omega
    refine ⟨?_, ?_, List.nodup_flatMap.2 ⟨fun e he => ?_, ?_⟩⟩
    · rintro (h | h)
      · omega
      · have := hp _ _ h
        omega
    · intro h
      have := hp _ _ h
      omega
    · have := hM e he
      simp only [path, (hw.2 e he).2.2, ite_false, old]
      simp
      omega
    · refine hw.1.imp_of_mem fun {e e'} he he' hne => ?_
      rw [Function.onFun, List.disjoint_left]
      rintro ⟨a, b⟩ h h'
      have h₁ := hM e he
      have h₂ := hM e' he'
      have h₃ := mid_div (hw.2 e he).2.1
      have h₄ := mid_div (hw.2 e' he').2.1
      simp only [path, (hw.2 e he).2.2, (hw.2 e' he').2.2, ite_false, old, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false] at h h'
      have h₅ : mid i.1 e = mid i.1 e' := by omega
      rw [h₅, h₄] at h₃
      exact hne h₃.symm
  · rintro ⟨a, b⟩ h
    simp only
    change a < i.1 * i.1 + 2 + i.1 ∧ b < i.1 * i.1 + 2 + i.1 ∧ a ≠ b
    rcases (mem_target hw).1 h with h | h | ⟨e, he, h⟩
    · omega
    · omega
    · have h₁ := hM e he
      obtain ⟨h₂, h₃, -⟩ := hw.2 e he
      unfold old at h
      omega

/-- If the new instance is well formed, then so is the old one. -/
private theorem wellFormed_of_target {i : FeedbackArcSetInstance}
    (hw : FeedbackArcSet.WellFormed (target i)) : FeedbackArcSet.WellFormed i := by
  have hsub : ∀ e ∈ i.2.1, ∀ a ∈ path i.1 e, a ∈ (target i).2.1 := fun e he a ha =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨e, he, ha⟩))
  have hne : ∀ e ∈ i.2.1, e.1 ≠ e.2 := fun e he h =>
    (hw.2 _ (hsub e he (old i.1 e.1, old i.1 e.1) (by simp [path, h]))).2.2 rfl
  constructor
  · have h := (List.nodup_cons.1 (List.nodup_cons.1 hw.1).2).2
    refine (List.nodup_flatMap.1 h).2.imp_of_mem fun {e e'} he _ hd hee => ?_
    subst hee
    have hm : (old i.1 e.1, mid i.1 e) ∈ path i.1 e := by simp [path, hne e he]
    exact List.disjoint_left.1 hd hm hm
  · intro e he
    have h₁ := (hw.2 _ (hsub e he (old i.1 e.1, mid i.1 e) (by simp [path, hne e he]))).1
    have h₂ := (hw.2 _ (hsub e he (mid i.1 e, old i.1 e.2) (by simp [path, hne e he]))).2.1
    change i.1 * i.1 + 2 + e.1 < i.1 * i.1 + 2 + i.1 at h₁
    change i.1 * i.1 + 2 + e.2 < i.1 * i.1 + 2 + i.1 at h₂
    exact ⟨by omega, by omega, hne e he⟩

/-! ### The line digraph -/

/-- For well-formed input, old `u` corresponds to the arc `4 * old n u → 4 * old n u + 1`. The
index `mid n (u, v)` of a listed arc connects the head of that arc for `u` to the tail of the one
for `v`. Indices `n²` and `n² + 1` give the opposite arcs between `4 n²` and `4 n² + 1`. For `a <
n²` with `(a / n, a % n) ∉ E`, use the isolated arc `4 a + 2 → 4 a + 3`. -/
private def tail (n : ℕ) (E : List (ℕ × ℕ)) (a : ℕ) : ℕ :=
  if a < n * n then if (a / n, a % n) ∈ E then 4 * old n (a / n) + 1 else 4 * a + 2
  else if a = n * n + 1 then 4 * (n * n) + 1 else 4 * a

private def head (n : ℕ) (E : List (ℕ × ℕ)) (a : ℕ) : ℕ :=
  if a < n * n then if (a / n, a % n) ∈ E then 4 * old n (a % n) else 4 * a + 3
  else if a = n * n + 1 then 4 * (n * n) else 4 * a + 1

private theorem isEdgeDigraph_target {i : FeedbackArcSetInstance}
    (hw : FeedbackArcSet.WellFormed i) : IsEdgeDigraph (target i).1 (target i).2.1 := by
  obtain ⟨n, E, K⟩ := i
  have hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := hw.2
  have hlt : ∀ a, a < n * n + 2 + n → tail n E a < 4 * (n * n + 2 + n) ∧
      head n E a < 4 * (n * n + 2 + n) := by
    intro a ha
    unfold tail head
    split_ifs with h₁ h₂
    · have := hE _ h₂
      simp only at this
      unfold old
      omega
    all_goals omega
  refine ⟨4 * (n * n + 2 + n), fun a => ⟨tail n E a, (hlt a a.2).1⟩,
    fun a => ⟨head n E a, (hlt a a.2).2⟩, fun a b hab => ?_, fun a b => ?_⟩
  · simp only [Prod.mk.injEq, Fin.mk.injEq] at hab
    obtain ⟨h₁, h₂⟩ := hab
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    simp only at h₁ h₂
    refine Fin.ext ?_
    simp only
    unfold tail at h₁
    unfold head at h₂
    unfold old at h₁ h₂
    split_ifs at h₁ h₂ <;> try omega
    -- Two new vertices of arcs of `E`.
    have h₃ : a / n = b / n := by omega
    have h₄ : a % n = b % n := by omega
    rw [← Nat.div_add_mod a n, ← Nat.div_add_mod b n, h₃, h₄]
  · obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    rw [mem_target hw, Fin.ext_iff]
    simp only
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · simp [tail, head]
      · simp [tail, head]
      · have h₁ := mid_lt (hE e he).1 (hE e he).2.1
        have h₂ := mid_div (hE e he).2.1
        have h₃ : ¬ old n e.1 < n * n := by unfold old; omega
        have h₄ : old n e.1 ≠ n * n + 1 := by unfold old; omega
        unfold head tail
        simp only [h₁, h₂, h₃, h₄, he, ite_true, ite_false]
        rw [show mid n e / n = e.1 from (Prod.ext_iff.1 h₂).1]
      · have h₁ := mid_lt (hE e he).1 (hE e he).2.1
        have h₂ := mid_div (hE e he).2.1
        have h₃ : ¬ old n e.2 < n * n := by unfold old; omega
        have h₄ : old n e.2 ≠ n * n + 1 := by unfold old; omega
        unfold head tail
        simp only [h₁, h₂, h₃, h₄, he, ite_true, ite_false]
        rw [show mid n e % n = e.2 from (Prod.ext_iff.1 h₂).2]
    · intro h
      have hm : ∀ c, n * (c / n) + c % n = c := fun c => Nat.div_add_mod c n
      unfold head tail old at h
      split_ifs at h with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ <;> try omega
      · -- `a` is the new vertex of an arc.
        refine Or.inr (Or.inr ⟨_, h₂, Or.inr ⟨?_, ?_⟩⟩)
        · simp only [mid]
          rw [Nat.mul_comm, hm]
        · simp only [old]
          omega
      · first
          | (left; omega)
          | (right; left; omega)
          | (refine Or.inr (Or.inr ⟨_, by assumption, Or.inl ⟨?_, ?_⟩⟩)
             · simp only [old]
               omega
             · simp only [mid]
               rw [Nat.mul_comm, hm])

/-! ### Correctness -/

/-- A well-formed instance is feasible exactly when the new instance is feasible. -/
private theorem feasible_iff {i : FeedbackArcSetInstance} (hw : FeedbackArcSet.WellFormed i) :
    FeedbackArcSetFeasible i ↔ FeedbackArcSetFeasible (target i) := by
  rw [feasible_iff_rank hw, feasible_iff_rank (target_wellFormed hw)]
  have hlen : ∀ r : ℕ → ℕ, ((target i).2.1.filter fun e => decide (r e.2 ≤ r e.1)).length =
      (if r (i.1 * i.1 + 1) ≤ r (i.1 * i.1) then 1 else 0) +
      ((if r (i.1 * i.1) ≤ r (i.1 * i.1 + 1) then 1 else 0) +
      (i.2.1.map fun e => (if r (mid i.1 e) ≤ r (old i.1 e.1) then 1 else 0) +
        if r (old i.1 e.2) ≤ r (mid i.1 e) then 1 else 0).sum) := by
    intro r
    simp only [target, ← List.countP_eq_length_filter, List.countP_cons, decide_eq_true_eq,
      List.countP_flatMap]
    have : (i.2.1.map fun e => List.countP (fun e => decide (r e.2 ≤ r e.1)) (path i.1 e)) =
        i.2.1.map fun e => (if r (mid i.1 e) ≤ r (old i.1 e.1) then 1 else 0) +
          if r (old i.1 e.2) ≤ r (mid i.1 e) then 1 else 0 := by
      refine List.map_congr_left fun e he => ?_
      simp only [path, (hw.2 e he).2.2, ite_false, List.countP_cons, List.countP_nil,
        decide_eq_true_eq]
      omega
    rw [show (List.countP (fun e => decide (r e.2 ≤ r e.1)) ∘ path i.1) = fun e =>
      List.countP (fun e => decide (r e.2 ≤ r e.1)) (path i.1 e) from rfl, this]
    omega
  have hcount : ∀ r : ℕ → ℕ, (i.2.1.filter fun e => decide (r e.2 ≤ r e.1)).length =
      (i.2.1.map fun e => if r e.2 ≤ r e.1 then 1 else 0).sum := by
    intro r
    rw [← List.countP_eq_length_filter]
    induction i.2.1 with
    | nil => rfl
    | cons e l ih =>
      rw [List.countP_cons, List.map_cons, List.sum_cons, ih]
      simp only [decide_eq_true_eq]
      omega
  constructor
  · rintro ⟨r, h⟩
    let r' : ℕ → ℕ := fun a =>
      if a < i.1 * i.1 then 2 * r (a / i.1) + 1 else if a = i.1 * i.1 then 0
      else if a = i.1 * i.1 + 1 then 1 else 2 * r (a - (i.1 * i.1 + 2))
    have hold : ∀ u, r' (old i.1 u) = 2 * r u := fun u => by
      have h₁ : ¬ old i.1 u < i.1 * i.1 := by unfold old; omega
      have h₂ : old i.1 u ≠ i.1 * i.1 := by unfold old; omega
      have h₃ : old i.1 u ≠ i.1 * i.1 + 1 := by unfold old; omega
      simp only [r', h₁, h₂, h₃, ite_false]
      rw [show old i.1 u - (i.1 * i.1 + 2) = u by unfold old; omega]
    have hmid : ∀ e ∈ i.2.1, r' (mid i.1 e) = 2 * r e.1 + 1 := fun e he => by
      have h₁ := mid_lt (hw.2 e he).1 (hw.2 e he).2.1
      have h₂ := (Prod.ext_iff.1 (mid_div (n := i.1) (hw.2 e he).2.1)).1
      simp only [r', h₁, ite_true]
      rw [show mid i.1 e / i.1 = e.1 from h₂]
    have h₀ : r' (i.1 * i.1) = 0 := by simp [r']
    have h₁ : r' (i.1 * i.1 + 1) = 1 := by simp [r']
    refine ⟨r', ?_⟩
    rw [hlen, h₀, h₁]
    have : (i.2.1.map fun e => (if r' (mid i.1 e) ≤ r' (old i.1 e.1) then 1 else 0) +
        if r' (old i.1 e.2) ≤ r' (mid i.1 e) then 1 else 0) =
        i.2.1.map fun e => if r e.2 ≤ r e.1 then 1 else 0 := by
      refine List.map_congr_left fun e he => ?_
      rw [hold, hold, hmid e he]
      split_ifs <;> omega
    rw [this, ← hcount]
    have hle := List.length_filter_le (fun e : ℕ × ℕ => decide (r e.2 ≤ r e.1)) i.2.1
    have : (target i).2.2 = min i.2.2 i.2.1.length + 1 := rfl
    rw [this]
    simp
    omega
  · rintro ⟨r, h⟩
    refine ⟨fun u => r (old i.1 u), ?_⟩
    rw [hcount fun u => r (old i.1 u)]
    rw [hlen] at h
    have h₁ : (i.2.1.map fun e => if r (old i.1 e.2) ≤ r (old i.1 e.1) then 1 else 0).sum ≤
        (i.2.1.map fun e => (if r (mid i.1 e) ≤ r (old i.1 e.1) then 1 else 0) +
          if r (old i.1 e.2) ≤ r (mid i.1 e) then 1 else 0).sum := by
      refine List.sum_le_sum fun e _ => ?_
      split_ifs <;> omega
    have h₂ : (target i).2.2 = min i.2.2 i.2.1.length + 1 := rfl
    rw [h₂] at h
    have h₃ : 1 ≤ (if r (i.1 * i.1 + 1) ≤ r (i.1 * i.1) then 1 else 0) +
        if r (i.1 * i.1) ≤ r (i.1 * i.1 + 1) then 1 else 0 := by
      split_ifs <;> omega
    omega

private theorem target_correct (i : FeedbackArcSetInstance) :
    FeedbackArcSet.WellFormed i ∧ FeedbackArcSetFeasible i ↔
      WellFormed (target i) ∧ FeedbackArcSetFeasible (target i) := by
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨⟨target_wellFormed hw, isEdgeDigraph_target hw, Nat.succ_pos _, ?_⟩,
      (feasible_iff hw).1 h⟩
    have hlen : (i.2.1.flatMap (path i.1)).length = 2 * i.2.1.length := by
      rw [List.length_flatMap, List.map_congr_left (g := fun _ => 2) fun e he => by
        simp [path, (hw.2 e he).2.2]]
      simp [Nat.mul_comm]
    change min i.2.2 i.2.1.length + 1 ≤ (i.2.1.flatMap (path i.1)).length + 1 + 1
    omega
  · rintro ⟨hw, h⟩
    have hw' := wellFormed_of_target hw.1
    exact ⟨hw', (feasible_iff hw').2 h⟩

/-! ### Polynomial time -/

private theorem polyTarget : PolyRaw target := by
  have hold {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun a => old (f a) (g a) :=
    ((hf.natMul hf).natAdd (PolyRaw.const 2)).natAdd hg
  have hmid {α : Type} [BitstringEncoding α] {f : α → ℕ} {g : α → ℕ × ℕ} (hf : PolyRaw f)
      (hg : PolyRaw g) : PolyRaw fun a => mid (f a) (g a) :=
    ((hg.comp PolyRaw.fst).natMul hf).natAdd (hg.comp PolyRaw.snd)
  have hE : PolyRaw fun i : FeedbackArcSetInstance => i.2.1 := PolyRaw.snd_fst
  have hsq : PolyRaw fun i : FeedbackArcSetInstance => i.1 * i.1 := PolyRaw.fst.natMul PolyRaw.fst
  have hpath : PolyRaw fun i : FeedbackArcSetInstance => i.2.1.flatMap (path i.1) := by
    have h₁ : PolyRaw fun q : FeedbackArcSetInstance × (ℕ × ℕ) => old q.1.1 q.2.1 :=
      hold (PolyRaw.fst.comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.fst)
    have h₂ : PolyRaw fun q : FeedbackArcSetInstance × (ℕ × ℕ) => old q.1.1 q.2.2 :=
      hold (PolyRaw.fst.comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.snd)
    have h₃ : PolyRaw fun q : FeedbackArcSetInstance × (ℕ × ℕ) => mid q.1.1 q.2 :=
      hmid (PolyRaw.fst.comp PolyRaw.fst) PolyRaw.snd
    refine hE.listFlatMap (f := fun i e => path i.1 e) ?_
    refine ((PolyRaw.snd.comp PolyRaw.natEq).ite (PolyRaw.singleton (h₁.pair h₁))
      (PolyRaw.cons (h₁.pair h₃) (PolyRaw.singleton (h₃.pair h₂)))).congr fun q => ?_
    simp only [decide_eq_true_eq, path]
  have hK : PolyRaw fun i : FeedbackArcSetInstance => min i.2.2 i.2.1.length + 1 := by
    have hk : PolyRaw fun i : FeedbackArcSetInstance => i.2.2 := PolyRaw.snd_snd
    refine ((hk.natSub (hk.natSub (hE.comp PolyRaw.length))).comp PolyRaw.succ).congr fun i => ?_
    omega
  exact ((hsq.natAdd (PolyRaw.const 2)).natAdd PolyRaw.fst).pair
    ((PolyRaw.cons (hsq.pair (hsq.comp PolyRaw.succ))
      (PolyRaw.cons ((hsq.comp PolyRaw.succ).pair hsq) hpath)).pair hK)

/-- **SAT reduces to FEEDBACK ARC SET on edge digraphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT8]; Gavril (1977). -/
public theorem satDec_polyManyOneRed_feedbackArcSetEdgeDigraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackArcSetEdgeDigraphDec := by
  apply FeedbackArcSet.satDec_polyManyOneRed_feedbackArcSet.trans
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list
    (polyCanonical_prod polyCanonical_nat polyCanonical_nat)) polyCanonical_nat)
  have hd := polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)
  have h := PolyRaw.decodeElim hc hd polyTarget (0, [], 0)
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff, Function.comp_apply]
  unfold feedbackArcSetDec feedbackArcSetEdgeDigraphDec
  rw [bitDecode_bitEncode]
  cases bitDecode (α := FeedbackArcSetInstance) x with
  | none => simp [WellFormed]
  | some i =>
    classical
    rw [Option.elim_some, decide_eq_true_eq, decide_eq_true_eq]
    exact target_correct i

end MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraph
