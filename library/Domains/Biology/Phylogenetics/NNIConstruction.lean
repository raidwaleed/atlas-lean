/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.NNIEncoding

/-!
# Two arrangements of the same leaves

An arc occurrence supplies a leaf to its tail in the first tree and to its head in the second.
Each vertex has a string of private leaves attached above those incident leaves. Reading these
strings from opposite ends in the two trees is what permits a one-step-per-leaf sweep.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NNIDistance.Internal

open MetaMathlibExt.Complexity.NPComplete.TreeDistance.Internal

/- A loopless list of arcs on the vertices below N, closed under reversal, with
an outgoing arc at every vertex. Repeated arcs represent distinct leaves. -/
structure Input (N : ℕ) (E : List (ℕ × ℕ)) : Prop where
  valid : ∀ e ∈ E, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2
  sym : ∀ e ∈ E, e.swap ∈ E
  incident : ∀ i < N, ∃ j, (i,j) ∈ E

-- Choose the tail in the first tree and the head in the second.
def endpoint (d : Bool) (e : ℕ × ℕ) := if d then e.2 else e.1

-- Arc labels at vertex i on the chosen side, in occurrence order, numbered from one.
def ports (E : List (ℕ × ℕ)) (d : Bool) (i : ℕ) : List ℕ :=
  E.zipIdx.flatMap fun q => if decide (endpoint d q.1 = i) then [1 + q.2] else []

-- The B private labels of vertex i, following the M arc labels.
def beads (M B i : ℕ) := (List.range B).map fun j => (1 + M + i * B) + j

-- The two trees attach the private labels in opposite orders.
def strand (M B : ℕ) (d : Bool) (i : ℕ) :=
  if d then (beads M B i).reverse else beads M B i

-- Each block starts with the incident arc leaves and ends with a private strand.
def blocks (N B : ℕ) (E : List (ℕ × ℕ)) (d : Bool) :=
  (List.range N).map fun i => ports E d i ++ strand E.length B d i

-- The root follows leaf zero, all arc leaves and all private leaves.
def rootIndex (N M B : ℕ) := 1 + M + N * B

-- Tree record on 2m vertices with the taxa numbered 0 through m.
def data (m : ℕ) (W : List (List ℕ)) : TBRDistance.TreeData :=
  (2 * m, treeEdges m W, List.range (m + 1))

variable {N B M i j x : ℕ} {E : List (ℕ × ℕ)} {d : Bool}

private theorem mem_ports : x ∈ ports E d i ↔
    ∃ e k, (e,k) ∈ E.zipIdx ∧ endpoint d e = i ∧ x = 1 + k := by
  simp only [ports, List.mem_flatMap, Prod.exists]
  refine exists_congr fun u => exists_congr fun v => exists_congr fun k =>
    and_congr_right fun _ => ?_
  by_cases h : endpoint d (u,v) = i <;> simp [h]

-- Every arc label is at most the number of arcs.
theorem port_le (h : x ∈ ports E d i) : x ≤ E.length := by
  obtain ⟨e, k, he, -, rfl⟩ := mem_ports.mp h
  have := List.mem_zipIdx he
  omega

-- Two opposite port lists intersect exactly when there is an arc from i to j.
theorem port_edge : (∃ x, x ∈ ports E false i ∧ x ∈ ports E true j) ↔ (i,j) ∈ E := by
  constructor
  · rintro ⟨x, hx, hx'⟩
    obtain ⟨e, k, he, rfl, rfl⟩ := mem_ports.mp hx
    obtain ⟨f, l, hf, rfl, hl⟩ := mem_ports.mp hx'
    obtain rfl : k = l := by omega
    have h : e = f := (List.mem_zipIdx he).2.2.trans (List.mem_zipIdx hf).2.2.symm
    subst f
    change e ∈ E
    rw [← List.zipIdx_map_fst 0 E]
    exact List.mem_map.mpr ⟨_, he, rfl⟩
  · intro h
    rw [← List.zipIdx_map_fst 0 E] at h
    obtain ⟨⟨e, k⟩, he, rfl⟩ := List.mem_map.mp h
    exact ⟨1 + k, mem_ports.mpr ⟨(i,j), k, he, rfl, rfl⟩,
      mem_ports.mpr ⟨(i,j), k, he, rfl, rfl⟩⟩

-- Every vertex has at least one port on either side.
theorem Input.ne (g : Input N E) (d : Bool) (hi : i < N) : ports E d i ≠ [] := by
  obtain ⟨j, he⟩ := g.incident i hi
  obtain ⟨x, hx, -⟩ := port_edge.mpr he
  obtain ⟨y, -, hy⟩ := port_edge.mpr (show (j,i) ∈ E from g.sym _ he)
  cases d
  · exact List.ne_nil_of_mem hx
  · exact List.ne_nil_of_mem hy

private theorem pick (i x : ℕ) (l : List ℕ) (hn : l.Nodup) (hi : i ∈ l) :
    (l.flatMap fun j => if decide (i = j) then [x] else []) = [x] := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hi with rfl | h
    · have h0 : (l.flatMap fun j => if decide (i = j) then [x] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro y hy
        simp [show i ≠ y from fun he => ha (he ▸ hy)]
      rw [List.flatMap_cons, h0]; simp
    · have hne : i ≠ a := fun he => ha (he ▸ h)
      rw [List.flatMap_cons, ih hl h]; simp [hne]

-- On either side the port lists partition the arc labels.
theorem Input.ports_perm (g : Input N E) (d : Bool) :
    ((List.range N).flatMap (ports E d)).Perm ((List.range E.length).map (1 + ·)) := by
  have aux (L : List ((ℕ × ℕ) × ℕ)) (h : ∀ p ∈ L, endpoint d p.1 < N) :
      ((List.range N).flatMap fun i => L.flatMap fun q =>
        if decide (endpoint d q.1 = i) then [1 + q.2] else []).Perm (L.map fun q => 1 + q.2) := by
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.flatMap_cons, List.map_cons]
      apply (List.flatMap_append_perm _ _ _).symm.trans
      rw [pick _ _ _ List.nodup_range (List.mem_range.mpr (h _ List.mem_cons_self))]
      exact (ih fun p hp => h p (List.mem_cons_of_mem _ hp)).cons _
  have h : ∀ p ∈ E.zipIdx, endpoint d p.1 < N := by
    intro p hp
    have he : p.1 ∈ E := by
      rw [← List.zipIdx_map_fst 0 E]; exact List.mem_map_of_mem hp
    obtain ⟨hl, hr, -⟩ := g.valid _ he
    unfold endpoint; split <;> assumption
  refine (aux _ h).trans (List.Perm.of_eq ?_)
  simpa only [List.map_map, Function.comp_def, List.range_eq_range'] using
    congrArg (List.map (1 + ·)) (List.zipIdx_map_snd 0 E)

-- Orientation does not affect the strand length.
theorem len_strand (M B : ℕ) (d : Bool) (i : ℕ) : (strand M B d i).length = B := by
  cases d <;> simp [strand, beads]

-- The private labels of a vertex form the same interval in either orientation.
theorem mem_strand : x ∈ strand M B d i ↔ ∃ j < B, 1 + M + i * B + j = x := by
  cases d <;> simp [strand, beads]

-- Private labels lie above the arc labels.
theorem strand_gt (hx : x ∈ strand M B d i) : M < x := by
  obtain ⟨j, hj, rfl⟩ := mem_strand.mp hx
  omega

-- A private label identifies its vertex, even across the two trees.
theorem strand_unique {d' : Bool} (hx : x ∈ strand M B d i) (hy : x ∈ strand M B d' j) :
    i = j := by
  obtain ⟨a, ha, rfl⟩ := mem_strand.mp hx
  obtain ⟨b, hb, e⟩ := mem_strand.mp hy
  rcases lt_trichotomy i j with h | h | h
  · have := Nat.mul_le_mul_right B h
    rw [Nat.succ_mul] at this
    omega
  · exact h
  · have := Nat.mul_le_mul_right B h
    rw [Nat.succ_mul] at this
    omega

private theorem beads_all (N M B : ℕ) :
    ((List.range N).flatMap (beads M B)) = (List.range (N * B)).map (1 + M + ·) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append]
    simp [beads, List.map_map, Function.comp_def, Nat.add_assoc]

-- The block lists on both sides satisfy the shared encoder’s partition conditions.
theorem Input.layout (g : Input N E) (B : ℕ) (d : Bool) :
    Layout (rootIndex N E.length B) (blocks N B E d) := by
  constructor
  · rw [blocks, ← List.flatMap_def]
    have hp : ((List.range N).flatMap (strand E.length B d)).Perm
        ((List.range N).flatMap (beads E.length B)) := by
      apply List.Perm.flatMap_left
      intro i _
      cases d
      · exact List.Perm.refl _
      · exact List.reverse_perm _
    refine ((List.flatMap_append_perm (List.range N) (ports E d)
      (strand E.length B d)).symm.trans ((g.ports_perm d).append hp) |>.cons 0).trans ?_
    rw [beads_all, rootIndex, List.range_add, List.range_add]
    exact List.Perm.refl _
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    exact fun he => g.ne d (List.mem_range.mp hi) (List.append_eq_nil_iff.mp he).1

end MetaMathlibExt.Complexity.NPComplete.NNIDistance.Internal
