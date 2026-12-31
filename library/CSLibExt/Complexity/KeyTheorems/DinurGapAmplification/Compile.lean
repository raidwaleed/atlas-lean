/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.DinurGapAmplification.Wiring

/-!
# Compiling the split graph to a constraint list

The amplifier acts on alphabets of size at most three. Global and loop ports therefore use a
fixed table restricted to the declared alphabet, and local ports its diagonal. At the two sites
of an original constraint the matching ports keep its table, transposed at the second occurrence.
At every other site the matching port is a loop with the unrestricted table.
-/

@[expose] public section
noncomputable section

namespace MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal.Cloud

open Cslib.Complexity.PolynomialEncoding MathlibExt.Combinatorics DinurGraphPowering

variable (S : Seed) (I : CSPInstance)

def unrestricted := ((List.range 3).product (List.range 3)).filter fun p =>
  decide (p.1 < I.2.1 ∧ p.2 < I.2.1)

def diagonal := (unrestricted I).filter fun p => decide (p.1 = p.2)

def rel (x : ℕ) :=
  let o := readOcc S I x
  if used S I x then
    if o.2 then (row I o.1).2.2.map Prod.swap else (row I o.1).2.2
  else unrestricted I

def emit (x : ℕ) : Tag S → Edge
  | .inl i => (x, (turn (network S I) x i).1, unrestricted I)
  | .inr (.inl i) => (x, (jump S I x i).1, diagonal I)
  | .inr (.inr false) => (x, partner S I x, rel S I x)
  | .inr (.inr true) => (x, x, unrestricted I)

def block (x : ℕ) := (List.finRange (arity S)).map fun j => emit S I x ((tag S).symm j)

def tests := (List.range (network S I).length).flatMap (block S I)

def prep : CSPInstance := ((network S I).length, I.2.1, tests S I)

section Poly

variable {X : Type} [MetaMathlibExt.BitstringEncoding X] {J : X → CSPInstance}

@[local fun_prop] private theorem poly_sides (hj : PolyRaw J) : PolyRaw fun x => sides (J x) := by
  unfold sides; fun_prop

@[local fun_prop] private theorem poly_row {i : X → ℕ} (hj : PolyRaw J) (hi : PolyRaw i) :
    PolyRaw fun x => row (J x) (i x) := by unfold row; fun_prop

@[local fun_prop] private theorem poly_owner {o : X → Occ} (hj : PolyRaw J) (ho : PolyRaw o) :
    PolyRaw fun x => owner (J x) (o x) := by unfold owner; fun_prop

@[local fun_prop] private theorem poly_inc {v : X → ℕ} (hj : PolyRaw J) (hv : PolyRaw v) :
    PolyRaw fun x => incidence (J x) (v x) := by unfold incidence; fun_prop

@[local fun_prop] private theorem poly_local {v : X → ℕ} (hj : PolyRaw J) (hv : PolyRaw v) :
    PolyRaw fun x => localNet S (J x) (v x) := by
  exact (PolyRaw.listMap (f := fun _ _ => ()) (poly_inc hj hv) (PolyRaw.const _)).comp S.poly_build

@[local fun_prop] private theorem poly_names (hj : PolyRaw J) :
    PolyRaw fun x => names S (J x) := by unfold names active; fun_prop

@[local fun_prop] private theorem poly_network (hj : PolyRaw J) :
    PolyRaw fun x => network S (J x) := by
  exact (PolyRaw.listMap (f := fun _ _ => ()) (poly_names S hj) (PolyRaw.const _)).comp S.poly_build

@[local fun_prop] private theorem poly_address {v : X → ℕ} (hj : PolyRaw J) (hv : PolyRaw v) :
    PolyRaw fun x => address S (J x) (v x) := by unfold address; fun_prop

@[local fun_prop] private theorem poly_read {v : X → ℕ} (hj : PolyRaw J) (hv : PolyRaw v) :
    PolyRaw fun x => readOcc S (J x) (v x) := by
  let l (x : X) := incidence (J x) (address S (J x) (v x)).1
  let i (x : X) := (address S (J x) (v x)).2
  have h : PolyRaw (fun x => if i x < (l x).length then (l x).getD (i x) (0, false)
      else ((J x).2.2.length, false)) := by unfold i l; fun_prop
  refine h.congr fun x => ?_
  change _ = (l x).getD (i x) _
  split_ifs with hi
  · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi]
  · rw [List.getD_eq_default _ _ (by omega)]

@[local fun_prop] private theorem poly_number {o : X → Occ} (hj : PolyRaw J) (ho : PolyRaw o) :
    PolyRaw fun x => number S (J x) (o x) := by unfold number place; fun_prop

@[local fun_prop] private theorem poly_used {v : X → ℕ} (hj : PolyRaw J) (hv : PolyRaw v) :
    PolyRaw fun x => used S (J x) (v x) := by unfold used; fun_prop

private theorem poly_emit (i : Tag S) : PolyRaw fun p : CSPInstance × ℕ => emit S p.1 p.2 i := by
  rcases i with i | i | b
  · simp only [emit, unrestricted, turn]; fun_prop
  · simp only [emit, diagonal, unrestricted, jump, place?, place, turn]; fun_prop
  · have hswap : PolyRaw (fun x : ℕ × ℕ => Prod.swap x) := PolyRaw.snd.pair PolyRaw.fst
    cases b <;> simp only [emit, partner, rel, flip, unrestricted] <;> fun_prop

theorem poly_prep : PolyRaw (prep S) := by
  unfold prep tests block
  refine (PolyRaw.length_comp (poly_network S PolyRaw.id)).pair ((by fun_prop : PolyRaw
    (fun x : CSPInstance => x.2.1)).pair ?_)
  apply PolyRaw.listFlatMap (f := block S)
  · fun_prop
  exact PolyRaw.map_const _ (f := fun i (p : CSPInstance × ℕ) => emit S p.1 p.2 ((tag S).symm i))
    fun _ _ => poly_emit S _

end Poly

variable {S I}

theorem univ_iff (hq : I.2.1 ≤ 3) (a b : Fin I.2.1) :
    (a.val, b.val) ∈ unrestricted I := List.mem_filter.mpr
  ⟨List.mem_product.mpr ⟨List.mem_range.mpr (a.isLt.trans_le hq),
    List.mem_range.mpr (b.isLt.trans_le hq)⟩, decide_eq_true ⟨a.isLt, b.isLt⟩⟩

theorem diag_iff (hq : I.2.1 ≤ 3) (a b : Fin I.2.1) :
    (a.val, b.val) ∈ diagonal I ↔ a = b := by
  simp only [diagonal, List.mem_filter, univ_iff hq a b, true_and, decide_eq_true_eq, Fin.ext_iff]

-- The endpoint membership proof used in the reverse matching port.
private theorem rel_reverse (hq : I.2.1 ≤ 3) (x : Site S I) (a b : Fin I.2.1) :
    (a.val, b.val) ∈ rel S I x ↔ (b.val, a.val) ∈ rel S I (mate x) := by
  by_cases h : used S I x
  · obtain ⟨o, ho, rfl⟩ := (used_iff x).mp h
    rw [mate_position]
    simp only [rel, read_position, used_position, ite_true, flip]
    cases o.2 <;> simp
  · have hm : mate x = x := Fin.ext (ite_eq_right h)
    simp only [hm, rel, ite_eq_right h, univ_iff hq a b, univ_iff hq b a]

def testRel (p : Site S I × Fin (arity S)) (a b : Fin I.2.1) :=
  (a.val, b.val) ∈ (emit S I p.1 ((tag S).symm p.2)).2.2

def system (S : Seed) (I : CSPInstance) (hq : I.2.1 ≤ 3) :
    ConstraintGraph (Site S I) (arity S) (Fin I.2.1) where
  graph := graph S I
  constraint := testRel
  constraint_reverse := by
    rintro ⟨x, i⟩ a b
    obtain ⟨j, rfl⟩ := (tag S).surjective i
    rcases j with j | j | c
    · simp [testRel, graph, RotationMap.relabel, wires, overlay, emit, univ_iff hq]
    · simp [testRel, graph, RotationMap.relabel, wires, overlay, localWires, emit, diag_iff hq,
        eq_comm]
    · cases c
      · simpa [testRel, graph, RotationMap.relabel, wires, overlay, localWires, emit] using
          rel_reverse hq x a b
      · simp [testRel, graph, RotationMap.relabel, wires, overlay, localWires, emit, univ_iff hq]

private theorem source (S : Seed) (I : CSPInstance) (x : ℕ) (j : Tag S) :
    (emit S I x j).1 = x := by
  rcases j with _ | _ | b
  · rfl
  · rfl
  · cases b <;> rfl

private theorem block_filter (v x : ℕ) :
    (block S I v).filter (fun r => decide (r.1 = x)) = if v = x then block S I v else [] := by
  have h (r : Edge) (hr : r ∈ block S I v) : r.1 = v := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    exact source _ _ _ _
  split_ifs with he
  · exact List.filter_eq_self.mpr fun r hr => decide_eq_true ((h r hr).trans he)
  exact List.filter_eq_nil_iff.mpr fun r hr hh => he ((h r hr).symm.trans (of_decide_eq_true hh))

private theorem lookup_block (x : Site S I) :
    (tests S I).filter (fun r => decide (r.1 = x.val)) = block S I x := by
  rw [tests, List.filter_flatMap]
  simp_rw [block_filter]
  have h (l : List ℕ) (hnd : l.Nodup) (hx : x.val ∈ l) :
      (l.flatMap fun v => if v = x.val then block S I v else []) = block S I x := by
    induction l with
    | nil => simp at hx
    | cons a l ih =>
      rw [List.flatMap_cons]
      by_cases ha : a = x.val
      · subst a
        have hnil : (l.flatMap fun v => if v = x.val then block S I v else []) = [] :=
          List.flatMap_eq_nil_iff.mpr fun v hv => ite_eq_right
            (fun he : v = x.val => (List.nodup_cons.mp hnd).1 (he ▸ hv))
        simp [hnil]
      · rw [ite_eq_right ha, List.nil_append]
        exact ih (List.nodup_cons.mp hnd).2 ((List.mem_cons.mp hx).resolve_left (Ne.symm ha))
  exact h _ List.nodup_range (List.mem_range.mpr x.isLt)

theorem port_row (x : Site S I) (i : Fin (arity S)) :
    Regular.port (tests S I) x i = emit S I x ((tag S).symm i) := by
  rw [Regular.port, lookup_block, block, List.getD_eq_getElem _ _ (by simp)]
  simp

-- The emitted rows present the split graph in port order at each site.
theorem as_lists (S : Seed) (I : CSPInstance) (hq : I.2.1 ≤ 3) :
    Regular.Lists (tests S I) (system S I hq) := by
  constructor
  · have hr : List.range (network S I).length =
        (List.finRange (network S I).length).map Fin.val := by
      apply List.ext_getElem <;> simp
    have he : tests S I = (List.finRange (network S I).length).flatMap
        (fun u : Site S I => block S I u.val) := by rw [tests, hr, List.flatMap_map]
    conv_lhs => rw [he]
    unfold Regular.enum List.product
    rw [List.map_flatMap]
    apply List.Perm.flatMap_left
    intro v _
    have hp : (List.finRange (arity S)).Perm (Regular.allOf (Fin (arity S))) := by
      apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (Finset.nodup_toList _)).mpr
      simp
    rw [List.map_map]
    simp only [Function.comp_def, Regular.portRow, port_row]
    exact hp.map _
  rintro ⟨x, i⟩
  rw [Regular.portRow, port_row]
  refine ⟨source _ _ _ _, ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := (tag S).surjective i
    rcases j with j | j | c
    · have hturn := (net_spec S ((names S I).map fun _ => ())).2 x j
      simp only [Equiv.symm_apply_apply, emit, system, graph, RotationMap.relabel, wires, overlay]
      exact congrArg Prod.fst hturn
    · simp only [Equiv.symm_apply_apply, emit, system, graph, RotationMap.relabel, wires,
        overlay, localWires]; rfl
    · cases c <;> simp [emit, system, graph, RotationMap.relabel, wires, overlay, localWires, mate]
  · intro a b
    simp only [system, testRel]

theorem test_count (S : Seed) (I : CSPInstance) :
    (tests S I).length = (network S I).length * arity S := by
  simp [tests, block, List.length_flatMap, List.map_const', smul_eq_mul]

end MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal.Cloud
