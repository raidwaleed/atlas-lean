/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoP3sDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# PARTITION INTO PATHS OF LENGTH 2 belongs to NP

The verifier checks that the edge list is well formed and each ordered triple traces a path
in the undirected graph. All vertices in the triples are then in range. Checking that there are
`n` entries in total and none is repeated establishes coverage without enumerating vertices
from the binary count `n`.

On a yes-instance every vertex occurs on an input edge, and each vertex takes at most as many
bits as `n`. Thus a yes-instance of canonical encoding length `m` has an accepted list of
triples of encoded length at most `m * (10 * m + 5)`. The shared theorem `mem_NP_of_polyRaw`
handles decoding the instance and certificate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoP3s

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Certificate := List Triple

private def vertices (t : Triple) := [t.1, t.2.1, t.2.2]

private def traces (es : List (ℕ × ℕ)) (t : Triple) : Bool :=
  decide (t.1 ≠ t.2.2 ∧ ((t.1, t.2.1) ∈ es ∨ (t.2.1, t.1) ∈ es) ∧
    ((t.2.1, t.2.2) ∈ es ∨ (t.2.2, t.2.1) ∈ es))

private def check (i : PartitionIntoP3sInstance) (ts : Certificate) : Bool :=
  @decide (WellFormed i) (by unfold WellFormed; infer_instance) &&
    decide (3 * ts.length = i.1) && decide (ts.flatMap vertices).Nodup && ts.all (traces i.2)

private theorem slots (ts : List Triple) : (ts.flatMap vertices).length = 3 * ts.length := by
  simp [List.length_flatMap, vertices, Nat.mul_comm]

/-! ### Passing triples give a partition -/

private theorem endpoints {n x y : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es))
    (h : (x, y) ∈ es ∨ (y, x) ∈ es) : x < n ∧ y < n ∧ x ≠ y := by
  rcases h with h | h
  · obtain ⟨hx, hy, hne, -⟩ := hw.2 _ h
    exact ⟨hx, hy, hne⟩
  · obtain ⟨hy, hx, hne, -⟩ := hw.2 _ h
    exact ⟨hx, hy, Ne.symm hne⟩

private theorem unpack {n : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es))
    {ts : List Triple} (ht : ∀ t ∈ ts, traces es t = true) :
    ∃ us : List (List (Fin n)), us.flatten.map Fin.val = ts.flatMap vertices ∧
      (∀ u ∈ us, u.length = 3 ∧ u.Nodup) ∧
      ∀ u ∈ us, ∃ x ∈ u, ∃ y ∈ u, ∃ z ∈ u, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
        (Graph (n, es)).Adj x y ∧ (Graph (n, es)).Adj y z := by
  induction ts with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons t ts ih =>
    obtain ⟨us, hu, hd, hp⟩ := ih fun a ha => ht a (List.mem_cons_of_mem _ ha)
    obtain ⟨a, b, c⟩ := t
    obtain ⟨hac, hab, hbc⟩ := of_decide_eq_true (ht _ List.mem_cons_self)
    obtain ⟨ha, hb, hab'⟩ := endpoints hw hab
    obtain ⟨-, hc, hbc'⟩ := endpoints hw hbc
    let x : Fin n := ⟨a, ha⟩
    let y : Fin n := ⟨b, hb⟩
    let z : Fin n := ⟨c, hc⟩
    have hxy : x ≠ y := fun he => hab' (congrArg Fin.val he)
    have hyz : y ≠ z := fun he => hbc' (congrArg Fin.val he)
    have hxz : x ≠ z := fun he => hac (congrArg Fin.val he)
    refine ⟨[x, y, z] :: us, ?_, ?_, ?_⟩
    · rw [List.flatten_cons, List.map_append, hu]; rfl
    · intro u hmem
      rcases List.mem_cons.mp hmem with rfl | hm
      · simp [hxy, hyz, hxz]
      · exact hd _ hm
    · intro u hmem
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact ⟨x, by simp, y, by simp, z, by simp, hxy, hyz, hxz, ⟨hxy, hab⟩, ⟨hyz, hbc⟩⟩
      · exact hp _ hm

private theorem sound {n : ℕ} {es : List (ℕ × ℕ)} {ts : Certificate}
    (h : check (n, es) ts = true) : WellFormed (n, es) ∧ PartitionIntoP3sFeasible (n, es) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hw, hl⟩, hn⟩, ht⟩ := h
  obtain ⟨us, hu, hd, hp⟩ := unpack hw ht
  refine ⟨hw, us, ?_, hd, hp⟩
  rw [← hu] at hn
  refine (List.subperm_of_subset (hn.of_map Fin.val)
    (fun v _ => List.mem_finRange v)).perm_of_length_le ?_
  rw [List.length_finRange, ← List.length_map (f := Fin.val), hu, slots, hl]

/-! ### Orienting each path and bounding the witness -/

private theorem orient {n : ℕ} {es : List (ℕ × ℕ)} {us : List (List (Fin n))}
    (hd : ∀ u ∈ us, u.length = 3 ∧ u.Nodup)
    (hp : ∀ u ∈ us, ∃ x ∈ u, ∃ y ∈ u, ∃ z ∈ u, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      (Graph (n, es)).Adj x y ∧ (Graph (n, es)).Adj y z) :
    ∃ ts : List Triple, (ts.flatMap vertices).Perm (us.flatten.map Fin.val) ∧
      ∀ t ∈ ts, traces es t = true := by
  induction us with
  | nil => exact ⟨[], .refl _, by simp⟩
  | cons u us ih =>
    obtain ⟨ts, ht, hvalid⟩ := ih (fun a ha => hd a (List.mem_cons_of_mem _ ha))
      (fun a ha => hp a (List.mem_cons_of_mem _ ha))
    obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, ha, hb⟩ := hp u List.mem_cons_self
    have he : [x, y, z].Perm u := by
      refine (List.subperm_of_subset (by simp [hxy, hxz, hyz]) ?_).perm_of_length_le ?_
      · simp [List.cons_subset, hx, hy, hz]
      · simp [(hd u List.mem_cons_self).1]
    refine ⟨(x.val, y.val, z.val) :: ts, ?_, ?_⟩
    · rw [List.flatten_cons, List.map_append]
      exact (he.map Fin.val).append ht
    · intro t hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact decide_eq_true ⟨fun h => hxz (Fin.ext h), ha.2, hb.2⟩
      · exact hvalid _ hm

private theorem vertex_bound {es : List (ℕ × ℕ)} {ts : List Triple}
    (ht : ∀ t ∈ ts, traces es t = true) {n : ℕ}
    (hperm : (ts.flatMap vertices).Perm ((List.finRange n).map Fin.val)) : n ≤ 2 * es.length := by
  let ends := es.flatMap fun e => [e.1, e.2]
  have pair : ∀ a b, (a, b) ∈ es ∨ (b, a) ∈ es → a ∈ ends ∧ b ∈ ends := by
    intro a b hab
    rcases hab with h | h <;>
      exact ⟨List.mem_flatMap.mpr ⟨_, h, by simp⟩, List.mem_flatMap.mpr ⟨_, h, by simp⟩⟩
  have hsub : ts.flatMap vertices ⊆ ends := by
    intro v hv
    obtain ⟨t, hm, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨-, hab, hbc⟩ := of_decide_eq_true (ht _ hm)
    simp only [vertices, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact (pair _ _ hab).1
    · exact (pair _ _ hab).2
    · exact (pair _ _ hbc).2
  have h := (List.subperm_of_subset (hperm.nodup_iff.mpr
    ((List.nodup_finRange n).map Fin.val_injective)) hsub).length_le
  rw [hperm.length_eq] at h
  simpa [ends, List.length_flatMap, Nat.mul_comm] using h

private theorem complete {n : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es))
    (hf : PartitionIntoP3sFeasible (n, es)) :
    let m := (bitEncode (n, es)).length
    ∃ ts : Certificate, check (n, es) ts = true ∧ (bitEncode ts).length ≤ m * (10 * m + 5) := by
  intro m
  obtain ⟨us, hu, hd, hp⟩ := hf
  obtain ⟨ts, ht, hv⟩ := orient hd hp
  have perm := ht.trans (hu.map Fin.val)
  have hl : 3 * ts.length = n := by simpa only [slots, List.length_map, List.length_finRange]
    using perm.length_eq
  refine ⟨ts, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨hw, hl⟩, perm.nodup_iff.mpr ((List.nodup_finRange n).map Fin.val_injective)⟩, hv⟩
  · have hlen : ts.length ≤ m := by
      have hn := vertex_bound hv perm
      have he : es.length ≤ m := (PolyRaw.length_le_encode_list es).trans
        (PolyRaw.length_encode_snd_le (n, es))
      omega
    refine (PolyRaw.length_encode_list_le ts (5 * m + 2) ?_).trans (Nat.mul_le_mul hlen (by omega))
    intro t hm
    have hs : ∀ v ∈ vertices t, (bitEncode v).length ≤ m := by
      intro v hv'
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp (perm.subset (List.mem_flatMap.mpr ⟨t, hm, hv'⟩))
      exact (PolyRaw.length_encode_nat_mono w.isLt.le).trans (PolyRaw.length_encode_fst_le (n, es))
    have := hs t.1 (by simp [vertices])
    have := hs t.2.1 (by simp [vertices])
    have := hs t.2.2 (by simp [vertices])
    rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod t.2]
    omega

/-- **PARTITION INTO PATHS OF LENGTH 2 belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partitionIntoP3s_mem_NP :
    partitionIntoP3sDec ∈ Cslib.Complexity.NP := by
  have pairs := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have decPairs := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ PartitionIntoP3sFeasible i)
    (V := fun z => check z.1 z.2)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list pairs))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list decPairs))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat pairs))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat decPairs))
    ?_ ?_ (fun _ _ => sound) (Polynomial.X * (Polynomial.C 10 * Polynomial.X + Polynomial.C 5)) ?_
  · intro x
    cases hx : bitDecode (α := PartitionIntoP3sInstance) x <;> simp [partitionIntoP3sDec, hx]
  · unfold check
    delta traces vertices
    simp only [WellFormed, ← List.dedup_eq_self, Bool.decide_and, List.decide_forall_mem,
      ne_eq, decide_not, Bool.decide_or]
    fun_prop
  · rintro ⟨n, es⟩ ⟨hw, hf⟩
    simpa using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoP3s
