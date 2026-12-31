/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.NNIConstruction
public import Domains.Biology.Phylogenetics.NNISweep

/-!
# Constructing a short path from an independent set

The strings off the independent set can be compressed. Each string in the independent
set then has both lists of arc leaves available, one on either side, so one sweep suffices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NNIDistance.Internal

open MathlibExt.Biology.Phylogenetics.TreeCount PlaneTree

variable {N B : ℕ} {E : List (ℕ × ℕ)} {I : Finset ℕ} {J U D : List ℕ}

-- Moving the chosen vertices to the front of both spines.
private theorem partition_vertices (hi : ∀ i ∈ I, i < N) :
    (List.range N).Perm (I.toList ++ (Finset.range N \ I).toList) := by
  have hn : (I.toList ++ (Finset.range N \ I).toList).Nodup := by
    refine List.nodup_append.mpr ⟨I.nodup_toList, Finset.nodup_toList _, ?_⟩
    intro x hx y hy he
    subst y
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).2 (Finset.mem_toList.mp hx)
  rw [List.perm_ext_iff_of_nodup List.nodup_range hn]
  intro i
  simp only [List.mem_range, List.mem_append, Finset.mem_toList, Finset.mem_sdiff,
    Finset.mem_range]
  by_cases h : i ∈ I
  · exact iff_of_true (hi i h) (Or.inl h)
  · simp [h]

private theorem ports_parts (g : Input N E) (p : (List.range N).Perm (J ++ U)) (d : Bool) :
    ((J.flatMap (ports E d)) ++ U.flatMap (ports E d)).Perm
      ((List.range E.length).map (1 + ·)) := by
  rw [← List.flatMap_append]
  exact (p.symm.flatMap_right _).trans (g.ports_perm d)

-- The leaves left over after removing both sets of chosen ports are common to the two sides.
private theorem free_ports (g : Input N E) (p : (List.range N).Perm (J ++ U))
    (h : ∀ e ∈ E, ¬ (e.1 ∈ J ∧ e.2 ∈ J)) :
    ∃ D : List ℕ, ∀ d : Bool, (U.flatMap (ports E d)).Perm (J.flatMap (ports E (!d)) ++ D) := by
  let A := (List.range E.length).map (1 + ·)
  let L (d : Bool) := J.flatMap (ports E d)
  let R (d : Bool) := U.flatMap (ports E d)
  have nd : A.Nodup := List.nodup_range.map (fun _ _ => Nat.add_left_cancel)
  have perm : ∀ d, (L d ++ R d).Perm A := ports_parts g p
  have dis : ∀ x, x ∈ L false → x ∉ L true := by
    intro x hx hy
    obtain ⟨i, hi, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨j, hj, hy⟩ := List.mem_flatMap.mp hy
    exact h (i,j) (port_edge.mp ⟨_, hx, hy⟩) ⟨hi, hj⟩
  let keep := fun x => decide (x ∉ L false ∧ x ∉ L true)
  refine ⟨A.filter keep, fun d => ?_⟩
  have nod := fun b => List.nodup_append.mp ((perm b).nodup_iff.mpr nd)
  have hd : (L (!d) ++ A.filter keep).Nodup := by
    refine List.nodup_append.mpr ⟨(nod _).1, nd.filter _, ?_⟩
    intro x hx y hy he
    subst y
    have hh := of_decide_eq_true (List.mem_filter.mp hy).2
    cases d
    · exact hh.2 hx
    · exact hh.1 hx
  apply (List.perm_ext_iff_of_nodup (nod d).2.1 hd).mpr
  intro x
  have he : x ∈ L d ∨ x ∈ R d ↔ x ∈ A := List.mem_append.symm.trans (perm d).mem_iff
  have he' : x ∈ L (!d) ∨ x ∈ R (!d) ↔ x ∈ A := List.mem_append.symm.trans (perm (!d)).mem_iff
  have hn : x ∈ L d → x ∉ R d := fun hx hy => (nod d).2.2 x hx x hy rfl
  have hh := dis x
  rw [List.mem_append, List.mem_filter]
  change x ∈ R d ↔ x ∈ L (!d) ∨ x ∈ A ∧ decide (x ∉ L false ∧ x ∉ L true) = true
  rw [decide_eq_true_eq]
  cases d <;> simp only [Bool.not_false, Bool.not_true] at * <;> tauto

private def arm (E : List (ℕ × ℕ)) (B : ℕ) (d : Bool) (i : ℕ) : Shape :=
  comb (ports E d i ++ strand E.length B d i)

private def pairArm (E : List (ℕ × ℕ)) (B : ℕ) (d : Bool) (i : ℕ) : Shape :=
  node (arm E B d i) (comb (ports E (!d) i))

private def closed (M B i : ℕ) : Shape := comb (beads M B i)

private theorem compress_one (E : List (ℕ × ℕ)) (hB : 0 < B) (d : Bool) (i : ℕ)
    (hn : ports E d i ≠ []) (t : Shape) :
    Rot (node t (arm E B d i))
      (spine t ((ports E d i).map leaf ++ [closed E.length B i]))
      ((B + 1) + (ports E d i).length) := by
  let A := comb (ports E d i)
  let C := closed E.length B i
  have hb : beads E.length B i ≠ [] := by
    intro he
    have h := congrArg List.length he
    simp [beads] at h
    omega
  have hs : Rot (spine A ((strand E.length B d i).map leaf)) (node A C) B := by
    have hc := Rot.collapse A hb
    rw [show (beads E.length B i).length = B by simp [beads]] at hc
    cases d
    · exact hc.1
    · exact hc.2
  rw [arm, comb_append hn, spine_append]
  exact ((hs.right t).trans (Rot.assoc t A C).symm).trans
    ((Rot.collapse t hn).1.symm.left C)

private theorem combine_one (g : Input N E) (B : ℕ) (d : Bool) {i : ℕ} (hi : i < N) (t : Shape) :
    Rot (node t (pairArm E B d i))
      (spine t ([arm E B d i] ++ (ports E (!d) i).map leaf))
      (1 + (ports E (!d) i).length) :=
  (Rot.assoc t _ _).symm.trans (Rot.collapse _ (g.ne (!d) hi)).1.symm

private theorem sweep_one (g : Input N E) (B : ℕ) {i : ℕ} (hi : i < N) :
    Rot (pairArm E B false i) (pairArm E B true i) B := by
  simp only [pairArm, Bool.not_false, Bool.not_true, arm, comb_append (g.ne false hi),
    comb_append (g.ne true hi), strand, Bool.false_eq_true, ↓reduceIte, List.map_reverse]
  have h := Rot.sweep ((beads E.length B i).map leaf) (comb (ports E false i))
    (comb (ports E true i))
  rw [List.length_map, show (beads E.length B i).length = B by simp [beads]] at h
  exact h.trans (Rot.swap _ _)

private theorem sweep_many (g : Input N E) (B : ℕ) (J : List ℕ) (hj : ∀ i ∈ J, i < N)
    (t : Shape) : Rot (spine t (J.map (pairArm E B false)))
      (spine t (J.map (pairArm E B true))) (J.length * B) := by
  induction J generalizing t with
  | nil => rw [List.length_nil, Nat.zero_mul]; exact Rot.refl _
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, spine_cons, spine_cons, List.length_cons,
      Nat.succ_mul, Nat.add_comm]
    exact (((sweep_one g B (hj i List.mem_cons_self)).right t).under _).trans
      (ih (fun j hj' => hj j (List.mem_cons_of_mem i hj')) _)

private theorem permute_atoms (E : List (ℕ × ℕ)) (B : ℕ) (d : Bool)
    (hf : (U.flatMap (ports E d)).Perm (J.flatMap (ports E (!d)) ++ D)) :
    ((J.map (arm E B d)) ++ U.flatMap (fun i => (ports E d i).map leaf ++
      [closed E.length B i])).Perm
    ((J.flatMap (fun i => [arm E B d i] ++ (ports E (!d) i).map leaf)) ++
      (D.map leaf ++ U.map (closed E.length B))) := by
  have h1 := (List.flatMap_append_perm U (fun i => (ports E d i).map leaf)
    (fun i => [closed E.length B i])).symm
  have h2 := (List.flatMap_append_perm J (fun i => [arm E B d i])
    (fun i => (ports E (!d) i).map leaf)).symm
  rw [← List.map_flatMap, ← List.map_eq_flatMap] at h1
  rw [← List.map_flatMap, ← List.map_eq_flatMap] at h2
  apply (h1.append_left _).trans
  apply List.Perm.trans _ (h2.symm.append_right _)
  have h3 := hf.map (PlaneTree.leaf : ℕ → Shape)
  rw [List.map_append] at h3
  simp only [List.append_assoc]
  apply List.Perm.append_left
  rw [← List.append_assoc]
  exact h3.append_right _

private def allowance (N M : ℕ) := 5 * (N + M + 1) ^ 2

private theorem prepare (g : Input N E) (hB : 0 < B) (p : (List.range N).Perm (J ++ U))
    (d : Bool) (hf : (U.flatMap (ports E d)).Perm (J.flatMap (ports E (!d)) ++ D)) :
    Rot (display (blocks N B E d))
      (spine (spine (leaf 0) (J.map (pairArm E B d))) (D.map leaf ++ U.map (closed E.length B)))
      (U.length * B + allowance N E.length) := by
  have hj : ∀ i ∈ J, i < N := fun i hi =>
    List.mem_range.mp (p.mem_iff.mpr (List.mem_append_left _ hi))
  have hu : ∀ i ∈ U, i < N := fun i hi =>
    List.mem_range.mp (p.mem_iff.mpr (List.mem_append_right _ hi))
  let A := arm E B d
  let C := closed E.length B
  let a := leaf 0
  let t := spine a (J.map A)
  let tail := D.map leaf ++ U.map C
  have h1 : Rot (display (blocks N B E d)) (spine t (U.map A)) (2 * N ^ 2) := by
    have h := Rot.perm (p.map A) a
    rw [List.length_map, ← p.length_eq, List.length_range, List.map_append, spine_append] at h
    rw [display, blocks, List.map_map]
    exact h
  have h2 := Rot.expand U A (fun i => (ports E d i).map leaf ++ [C i])
    (fun i => (B + 1) + (ports E d i).length)
    (fun i hi => compress_one E hB d i (g.ne d (hu i hi))) t
  have h3 := Rot.perm (permute_atoms E B d hf) a
  rw [spine_append, spine_append a _ tail] at h3
  have h4 := (Rot.expand J (pairArm E B d)
    (fun i => [A i] ++ (ports E (!d) i).map leaf) (fun i => 1 + (ports E (!d) i).length)
    (fun i hi => combine_one g B d (hj i hi)) a).under tail
  refine (((h1.trans h2).trans h3).trans h4.symm).mono ?_
  have len := p.length_eq
  rw [List.length_range, List.length_append] at len
  have ports_len := (ports_parts g p d).length_eq
  rw [List.length_append, List.length_map, List.length_range] at ports_len
  have hf' := hf.length_eq
  rw [List.length_append] at hf'
  have hl : (J.flatMap (fun i => [arm E B d i] ++ (ports E (!d) i).map leaf)).length =
      J.length + (J.flatMap (ports E (!d))).length := by
    simp only [List.length_flatMap, List.length_append, List.length_map, List.length_cons,
      List.length_nil, List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul,
      Nat.zero_add, Nat.mul_one]
  rw [List.length_append, hl, List.length_append, List.length_map, List.length_map]
  simp only [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul,
    ← List.length_flatMap, Nat.mul_succ]
  have hsq : (J.length + (J.flatMap (ports E (!d))).length + (D.length + U.length)) ^ 2 ≤
      (N + E.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hs := Nat.pow_le_pow_left (show N ≤ N + E.length + 1 by omega) 2
  have hsmall : 2 * (N + E.length) ≤ (N + E.length + 1) ^ 2 := by
    rw [pow_two, Nat.add_mul, Nat.mul_succ, Nat.one_mul]
    omega
  unfold allowance
  omega

/- For a positive string width, an independent set gives a path saving one sweep
per selected vertex, with a quadratic allowance for rearranging the spines. -/
theorem Input.upper (g : Input N E) (hB : 0 < B) (hi : ∀ i ∈ I, i < N)
    (hind : ∀ e ∈ E, ¬ (e.1 ∈ I ∧ e.2 ∈ I)) :
    Rot (display (blocks N B E false)) (display (blocks N B E true))
      ((2 * N - I.card) * B + 10 * (N + E.length + 1) ^ 2) := by
  have p := partition_vertices hi
  obtain ⟨D, hf⟩ := free_ports g p (by simpa using hind)
  have h1 := prepare g hB p false (hf false)
  have h2 := prepare g hB p true (hf true)
  have h3 := sweep_many g B I.toList (fun i h => hi i (Finset.mem_toList.mp h)) (leaf 0)
  refine ((h1.trans (h3.under _)).trans h2.symm).mono ?_
  have h := p.length_eq
  rw [List.length_range, List.length_append, Finset.length_toList, Finset.length_toList] at h
  rw [Finset.length_toList, Finset.length_toList,
    show 2 * N - I.card = (Finset.range N \ I).card + I.card + (Finset.range N \ I).card by omega,
    Nat.add_mul, Nat.add_mul]
  unfold allowance
  omega

end MetaMathlibExt.Complexity.NPComplete.NNIDistance.Internal
