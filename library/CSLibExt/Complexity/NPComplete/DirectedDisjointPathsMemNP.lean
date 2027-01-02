/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DirectedDisjointPathsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# DIRECTED DISJOINT PATHS belongs to NP

The certificate lists one path per terminal pair. The verifier works on the decoded instance and
certificate. It checks that the instance is well formed, that there are as many paths as terminal
pairs, that each path is a simple path along the arcs, has all its vertices below the vertex count
`n` and joins the terminal pair at its position, and that no vertex lies on the paths at two
different positions.

Even when `n` is large, a simple path along the arcs has at most one more vertex than there are
arcs, and each vertex below `n` takes at most as many bits as `n` in canonical form. So a
yes-instance has an accepted certificate whose encoded length is at most cubic in the length of
the canonical encoding of the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DirectedDisjointPaths

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Instance := DirectedDisjointPathsInstance

/-! ### The check on decoded values -/

private def Path (i : Instance) (e : ℕ × ℕ) (l : List ℕ) : Prop :=
  l.Nodup ∧ l.length ≥ 1 ∧ l.getD 0 0 = e.1 ∧ l.getD (l.length - 1) 0 = e.2 ∧
    (∀ v ∈ l, v < i.1) ∧
    ∀ j ∈ List.range l.length, j + 1 = l.length ∨ DAdj i.2.1 (l.getD j 0) (l.getD (j + 1) 0)

private def Valid (i : Instance) (paths : List (List ℕ)) : Prop :=
  WellFormed i ∧ paths.length = i.2.2.length ∧
    (∀ p ∈ List.range i.2.2.length, Path i (i.2.2.getD p (0, 0)) (paths.getD p [])) ∧
    ∀ p ∈ List.range i.2.2.length, ∀ q ∈ List.range i.2.2.length,
      p = q ∨ ∀ v ∈ paths.getD p [], v ∉ paths.getD q []

private instance instDecidableValid (i : Instance) (paths : List (List ℕ)) :
    Decidable (Valid i paths) := by
  unfold Valid WellFormed Path
  infer_instance

private theorem exists_valid_iff (i : Instance) :
    (∃ paths, Valid i paths) ↔ WellFormed i ∧ DirectedDisjointPathsFeasible i := by
  simp only [Valid, Path, DirectedDisjointPathsFeasible, List.mem_range, exists_and_left]
  refine and_congr_right fun _ => exists_congr fun paths => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h, hd⟩
    refine ⟨fun p hp => ?_, fun p hp q hq hne v _ => (hd p hp q hq).resolve_left hne v⟩
    obtain ⟨hn, hl, hs, ht, hv, hstep⟩ := h p hp
    exact ⟨hn, hl, hs, ht, hv, fun j hj => (hstep j (by omega)).resolve_left hj.ne⟩
  · rintro ⟨h, hd⟩
    refine ⟨fun p hp => ?_, fun p hp q hq => or_iff_not_imp_left.mpr fun hne v hv =>
      hd p hp q hq hne v ((h p hp).2.2.2.2.1 v hv) hv⟩
    obtain ⟨hn, hl, hs, ht, hv, hstep⟩ := h p hp
    exact ⟨hn, hl, hs, ht, hv, fun j hj => (Nat.eq_or_lt_of_le hj).imp_right (hstep j)⟩

private theorem polyValid : PolyRaw fun q : Instance × List (List ℕ) =>
    decide (Valid q.1 q.2) := by
  simp only [Valid, WellFormed, Path, DAdj, List.contains_eq_mem, decide_eq_true_eq,
    ← List.dedup_eq_self, ne_eq, ge_iff_le, ← not_lt, Bool.decide_and, Bool.decide_or, decide_not,
    List.decide_forall_mem]
  fun_prop

/-! ### Certificate size -/

-- Apart from the first vertex, every vertex is the head of some arc, and no vertex repeats.
private theorem path_length {i : Instance} {e : ℕ × ℕ} {l : List ℕ} (hp : Path i e l) :
    l.length ≤ i.2.1.length + 1 := by
  obtain ⟨hnd, -, hs, -, -, hstep⟩ := hp
  have hsub : l ⊆ e.1 :: i.2.1.map Prod.snd := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    cases j with
    | zero => exact List.mem_cons.mpr (.inl (by rwa [List.getD_eq_getElem _ _ hj] at hs))
    | succ j =>
      have h := (hstep j (List.mem_range.mpr (by omega))).resolve_left (by omega)
      rw [DAdj, List.contains_iff_mem, List.getD_eq_getElem _ _ hj] at h
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, h, rfl⟩)
  simpa using (hnd.subperm hsub).length_le

private theorem certificate_bound {i : Instance} {paths : List (List ℕ)} (h : Valid i paths) :
    (bitEncode paths).length ≤ 2 * (bitEncode i).length ^ 3 + (bitEncode i).length := by
  obtain ⟨-, hlen, hp, -⟩ := h
  have hi := PolyRaw.length_encode_prod i
  have hi' := PolyRaw.length_encode_prod i.2
  have hE := PolyRaw.length_le_encode_list i.2.1
  have hP := PolyRaw.length_le_encode_list i.2.2
  rw [BinaryNatEncoding.length_bitEncode] at hi
  have hb : ∀ l ∈ paths, (bitEncode l).length ≤ (bitEncode i).length * (bitEncode i).length := by
    intro l hl
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl
    have hj' := hp j (List.mem_range.mpr (by omega))
    rw [List.getD_eq_getElem _ _ hj] at hj'
    have hl := path_length hj'
    exact (list_nat_encode_length_le _ i.1.size fun v hv =>
      Nat.size_le_size (hj'.2.2.2.2.1 v hv).le).trans (Nat.mul_le_mul (by omega) (by omega))
  exact (PolyRaw.length_encode_list_le paths _ hb).trans
    ((Nat.mul_le_mul_right _ (show _ ≤ (bitEncode i).length by omega)).trans_eq (by ring))

/-- **DIRECTED DISJOINT PATHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem directedDisjointPaths_mem_NP :
    directedDisjointPathsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (α := Instance) (β := List (List ℕ))
    (polyCanonical_prod cn (polyCanonical_prod cp cp))
    (polyDecodable_prod dn (polyDecodable_prod dp dp))
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (P := fun i => WellFormed i ∧ DirectedDisjointPathsFeasible i) (fun x => ?_) polyValid
    (fun i c h => (exists_valid_iff i).mp ⟨c, of_decide_eq_true h⟩)
    (2 * Polynomial.X ^ 3 + Polynomial.X) fun i h => ?_
  · cases h : bitDecode (α := Instance) x <;> simp [directedDisjointPathsDec, h]
  · obtain ⟨paths, hp⟩ := (exists_valid_iff i).mpr h
    exact ⟨paths, decide_eq_true hp, by simpa using certificate_bound hp⟩

end MetaMathlibExt.Complexity.NPComplete.DirectedDisjointPaths
