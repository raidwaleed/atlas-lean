/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.DinurGapAmplification.Round
import Mathlib.Tactic.Linarith

/-!
# Transferring solutions and bounding degrees

Label all sites in one cloud by the same original letter. Count incoming ports using the
reverse rotation, independently of how the variable indices were reassigned.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal.Cloud

open MathlibExt.Combinatorics Finset

variable {I : CSPInstance} {S : Seed}

private theorem table_wf (hw : CSPWellFormed I) (x : Site S I) (j : Tag S) :
    ∀ p ∈ (emit S I x j).2.2, p.1 < I.2.1 ∧ p.2 < I.2.1 := by
  have hall (p : ℕ × ℕ) (hp : p ∈ unrestricted I) := of_decide_eq_true (List.mem_filter.mp hp).2
  rcases j with _ | _ | b
  · exact hall
  · exact fun p hp => hall p (List.mem_filter.mp hp).1
  cases b
  · change ∀ p ∈ rel S I x, _
    by_cases h : used S I x
    · obtain ⟨o, ho, rfl⟩ := (used_iff x).mp h
      simp only [rel, read_position, used_position, ite_true]
      have he := (hw _ (row_mem I ⟨o.1, side_iff.mp ho⟩)).2.2
      split_ifs
      · intro p hp
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
        exact (he z hz).symm
      · exact he
    · simpa only [rel, ite_eq_right h] using hall
  · exact hall

public theorem well_formed (S : Seed) (I : CSPInstance) (hq : I.2.1 ≤ 3) (hw : CSPWellFormed I) :
    CSPWellFormed (prep S I) := by
  have hl := as_lists S I hq
  intro r hr
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp (hl.1.mem_iff.mp hr)
  obtain ⟨hu, hv, -⟩ := hl.2 p
  refine ⟨hu.trans_lt p.1.isLt, hv.trans_lt (Fin.isLt _), ?_⟩
  rw [Regular.portRow, port_row]
  exact table_wf hw _ _

private theorem local_address (x : Site S I) (i : Port S) :
    (address S I (localTurn x i).1).1 = (address S I x).1 := by
  by_cases h : place? S I x
  · obtain ⟨v, hv, y, rfl⟩ := locate x h
    rw [localTurn_embed, address_embed, address_embed]
  · have he : (localTurn x i).1 = x := by apply Fin.ext; simp [localTurn, jump, h]
    rw [he]

private theorem match_holds (hq : I.2.1 ≤ 3) (g : ℕ → Fin I.2.1)
    (hg : ∀ r ∈ I.2.2, ((g r.1).val, (g r.2.1).val) ∈ r.2.2) (x : Site S I) :
    ((g (address S I x).1).val, (g (address S I (mate x)).1).val) ∈ rel S I x := by
  by_cases h : used S I x
  · obtain ⟨o, ho, rfl⟩ := (used_iff x).mp h
    have hm := hg _ (row_mem I ⟨o.1, side_iff.mp ho⟩)
    change ((g (row I o.1).1).val, (g (row I o.1).2.1).val) ∈ (row I o.1).2.2 at hm
    rw [mate_position, rel, read_position, ite_eq_left (used_position S ho)]
    have haddr {p : Occ} (h : p ∈ sides I) : (address S I (position S h)).1 = owner I p :=
      congrArg Prod.fst (address_embed (owner_mem h) (rank S h))
    simp only [haddr, owner, flip]
    cases o.2 <;> simpa using hm
  · simp only [rel, ite_eq_right h]
    exact univ_iff hq _ _

private theorem all_hold (hq : I.2.1 ≤ 3) (g : ℕ → Fin I.2.1)
    (hg : ∀ r ∈ I.2.2, ((g r.1).val, (g r.2.1).val) ∈ r.2.2) :
    ∀ p : Dart S I, testRel p (g (address S I p.1).1)
      (g (address S I ((graph S I).rot p).1).1) := by
  rintro ⟨x, i⟩
  obtain ⟨j, rfl⟩ := (tag S).surjective i
  rcases j with j | j | c
  · simp [testRel, graph, RotationMap.relabel, wires, overlay, emit, univ_iff hq]
  · simp [testRel, graph, RotationMap.relabel, wires, overlay, localWires, emit, diag_iff hq,
      local_address]
  · cases c
    · simpa [testRel, graph, RotationMap.relabel, wires, overlay, localWires, emit] using
        match_holds hq g hg x
    · simp [testRel, graph, RotationMap.relabel, wires, overlay, localWires, emit, univ_iff hq]

-- Copy a satisfying assignment to every site in its variables' clouds.
public theorem complete (S : Seed) (I : CSPInstance) (hq : I.2.1 ≤ 3) (hp : 0 < I.2.1)
    (h : ∃ a, cspVal I a = 1) : ∃ b, cspVal (prep S I) b = 1 := by
  classical
  obtain ⟨a, ha⟩ := h
  let g (v : ℕ) : Fin I.2.1 := if h : v < I.1 then a ⟨v, h⟩ else ⟨0, hp⟩
  have hg (r : Edge) (hr : r ∈ I.2.2) : ((g r.1).val, (g r.2.1).val) ∈ r.2.2 := by
    have hne := List.ne_nil_of_mem hr
    have hlen : (I.2.2.length : ℚ) ≠ 0 := by simpa using hne
    rw [cspVal, ite_eq_right hne, div_eq_iff hlen, one_mul, Nat.cast_inj,
      List.length_filter_eq_length_iff] at ha
    obtain ⟨hu, hv, hh⟩ := of_decide_eq_true (ha _ hr)
    simpa only [g, dite_eq_left hu, dite_eq_left hv] using hh
  let b : State S I := fun x => g (address S I x).1
  have hbad : (bad b).card = 0 := by
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_iff_forall_notMem.mpr (fun p h =>
      (mem_filter.mp h).2 (all_hold hq g hg p))
  refine ⟨b, ?_⟩
  have hgap := (prep_gap b hq (1 - cspVal (prep S I) b)).mp (by linarith)
  rw [hbad, Nat.cast_zero] at hgap
  have hlen : 0 < ((prep S I).2.2.length : ℚ) := by
    change 0 < ((tests S I).length : ℚ)
    rw [test_count, arity_eq]
    have := (global_length S I).2.2
    positivity
  have hle : cspVal (prep S I) b ≤ 1 := by
    refine le_trans ((prep_gap b hq 0).mpr (by simp)) (by simp)
  exact hle.antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_left hgap hlen))

-- The rotation pairs incoming and outgoing ports, so together they count at most twice the arity.
public theorem degree_bound (S : Seed) (I : CSPInstance) (hq : I.2.1 ≤ 3) (v : ℕ) :
    cspDegree (prep S I) v ≤ 2 * arity S := by
  classical
  have hl := as_lists S I hq
  let out := univ.filter fun p : Dart S I => p.1.val = v
  let inc := univ.filter fun p : Dart S I => ((graph S I).rot p).1.val = v
  have ho : out.card ≤ arity S := by
    apply le_trans (b := (univ : Finset (Fin (arity S))).card) _ (by simp)
    apply Finset.card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
    intro x hx y hy h
    exact Prod.ext (Fin.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)) h
  have hi : inc.card ≤ out.card := by
    apply Finset.card_le_card_of_injOn (graph S I).rot
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    · exact (Function.Involutive.injective (graph S I).rot_rot).injOn
  unfold cspDegree
  change ((tests S I).filter _).length ≤ _
  rw [Regular.count_enum hl.1]
  refine le_trans (Finset.card_le_card (t := out ∪ inc) ?_) ((Finset.card_union_le _ _).trans
    (by omega))
  intro p hp
  have h := of_decide_eq_true (mem_filter.mp hp).2
  rw [(hl.2 p).1, (hl.2 p).2.1] at h
  simpa only [out, inc, mem_union, mem_filter, mem_univ, true_and, system] using h

end MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal.Cloud
