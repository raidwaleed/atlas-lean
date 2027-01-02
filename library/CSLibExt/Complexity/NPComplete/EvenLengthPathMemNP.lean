/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EvenLengthPathDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# EVEN LENGTH PATH (directed) belongs to NP

The certificate lists the internal vertices `w` of a path from `s` to `t`. The verifier checks that
the instance is well formed and, unless `s = t`, that the vertices `s :: (w ++ [t])` are distinct,
that zipping `s :: w` with `w ++ [t]` gives only listed arcs, and that the number of these arcs is
even. For `s = t` the zero-arc path suffices, whatever the certificate.

A simple path uses at most as many arcs as the input lists. This matters because the vertex count
is given in binary and can be exponentially larger.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EvenLengthPath

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The certificate on decoded instances -/

private def Fits (s t : ℕ) (E : List (ℕ × ℕ)) (w : List ℕ) : Prop :=
  s = t ∨ (s :: (w ++ [t])).Nodup ∧ (s :: w).zip (w ++ [t]) ⊆ E ∧ Even (w.length + 1)

private theorem steps_iff (E : List (ℕ × ℕ)) (s t : ℕ) (w : List ℕ) :
    (s :: w).zip (w ++ [t]) ⊆ E ↔ (s :: (w ++ [t])).IsChain (fun u v => (u, v) ∈ E) := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih => simp [List.cons_subset, ih, List.isChain_cons_cons]

-- The second projection of the checked arcs lists every vertex but the first.
private theorem destinations {s t : ℕ} {E : List (ℕ × ℕ)} {w : List ℕ}
    (hz : (s :: w).zip (w ++ [t]) ⊆ E) : w ++ [t] ⊆ E.map Prod.snd := by
  have he : ((s :: w).zip (w ++ [t])).map Prod.snd = w ++ [t] :=
    List.map_snd_zip (by simp)
  rw [← he]
  exact List.map_subset _ hz

private theorem sound {i : EvenLengthPathInstance} (hw : WellFormed i) {w : List ℕ}
    (h : Fits i.2.2.1 i.2.2.2 i.2.1 w) : EvenLengthPathFeasible i := by
  obtain ⟨n, E, s, t⟩ := i
  obtain ⟨-, hE, hs, ht⟩ := hw
  dsimp only at hE hs ht h
  refine ⟨⟨s, hs⟩, ⟨t, ht⟩, rfl, rfl, ?_⟩
  rcases h with rfl | ⟨hnd, hz, hp⟩
  · exact ⟨[⟨s, hs⟩], List.isChainFromTo_singleton, by simp, by simp⟩
  have hb : ∀ a ∈ w, a < n := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (destinations hz (List.mem_append_left _ ha))
    exact (hE e he).2.1
  let ws : List (Fin n) := w.attach.map fun a => ⟨a.val, hb a.val a.property⟩
  let p : List (Fin n) := ⟨s, hs⟩ :: (ws ++ [⟨t, ht⟩])
  have he : p.map Fin.val = s :: (w ++ [t]) := by simp [p, ws, Function.comp_def]
  have hc := (steps_iff E s t w).mp hz
  rw [← he, List.isChain_map] at hc
  rw [← he] at hnd
  exact ⟨p, ⟨hc, by simp [p], rfl, by simp [p]⟩, List.Nodup.of_map _ hnd,
    by simpa [p, ws] using hp⟩

private theorem complete {i : EvenLengthPathInstance} (hf : EvenLengthPathFeasible i) :
    ∃ w : List ℕ, Fits i.2.2.1 i.2.2.2 i.2.1 w ∧ w.length ≤ i.2.1.length ∧ ∀ a ∈ w, a < i.1 := by
  obtain ⟨n, E, s, t⟩ := i
  obtain ⟨u, v, hu, hv, p, hc, hnd, hp⟩ := hf
  dsimp only at hu hv ⊢
  rw [← hu, ← hv]
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hc.ne_nil
  have ha : a = u := hc.head_eq
  subst a
  by_cases hl : l = []
  · subst l
    have huv : u = v := hc.getLast_eq
    exact ⟨[], Or.inl (congrArg Fin.val huv), by simp, by simp⟩
  have he : l.dropLast ++ [v] = l := by
    have hv := hc.getLast_eq
    rw [List.getLast_cons hl] at hv
    rw [← hv, List.dropLast_append_getLast]
  let w := l.dropLast.map Fin.val
  have hm : (u :: l).map Fin.val = u.val :: (w ++ [v.val]) := by
    rw [List.map_cons, show w ++ [v.val] = l.map Fin.val from by
      simpa [w] using congrArg (List.map Fin.val) he]
  have hn := hnd.map Fin.val_injective
  have hchain : ((u :: l).map Fin.val).IsChain (fun x y => (x, y) ∈ E) :=
    (List.isChain_map _).mpr hc.isChain
  rw [hm] at hn hchain
  have hz := (steps_iff E _ _ _).mpr hchain
  have hlen := ((List.nodup_cons.mp hn).2.subperm (destinations hz)).length_le
  have hwl := congrArg List.length hm
  simp only [List.length_map, List.length_cons, List.length_append, List.length_nil] at hwl hlen hp
  refine ⟨w, Or.inr ⟨hn, hz, ?_⟩, by omega, ?_⟩
  · rwa [show w.length + 1 = l.length + 1 - 1 by omega]
  · intro a ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    exact b.isLt

/-! ### The verifier -/

private def Check (i : EvenLengthPathInstance) (w : List ℕ) : Prop :=
  WellFormed i ∧ Fits i.2.2.1 i.2.2.2 i.2.1 w

private instance instDecidableCheck (i : EvenLengthPathInstance) (w : List ℕ) :
    Decidable (Check i w) := by
  unfold Check WellFormed Fits
  infer_instance

attribute [local fun_prop] PolyRaw.zip BinaryNatGcd.mod2 in
private theorem polyCheck : PolyRaw fun q : EvenLengthPathInstance × List ℕ =>
    decide (Check q.1 q.2) := by
  simp only [Check, WellFormed, Fits, ← List.dedup_eq_self, List.subset_def, Nat.even_iff, ne_eq,
    Bool.decide_and, Bool.decide_or, decide_not, List.decide_forall_mem]
  fun_prop

-- A list of numbers below `n`, no longer than the arc list, has encoded length at most
-- `m (2 m + 1)`, `m` the encoded length of the instance.
private theorem certificate_bound {i : EvenLengthPathInstance} {w : List ℕ}
    (hl : w.length ≤ i.2.1.length) (hb : ∀ a ∈ w, a < i.1) :
    (bitEncode w).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  have hE := (PolyRaw.length_le_encode_list i.2.1).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  exact (PolyRaw.length_encode_list_le w _ fun a ha =>
    (PolyRaw.length_encode_nat_mono (hb a ha).le).trans (PolyRaw.length_encode_fst_le i)).trans
    (Nat.mul_le_mul_right _ (hl.trans hE))

/-- **EVEN LENGTH PATH (directed) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem evenLengthPath_mem_NP :
    evenLengthPathDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ca := polyCanonical_prod cn cn
  have da := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (α := EvenLengthPathInstance) (β := List ℕ)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list ca) ca))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list da) da))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ EvenLengthPathFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => have h := of_decide_eq_true h; ⟨h.1, sound h.1 h.2⟩)
    (Polynomial.X * (2 * Polynomial.X + 1)) fun i ⟨hw, hf⟩ => ?_
  · cases h : bitDecode (α := EvenLengthPathInstance) x <;> simp [evenLengthPathDec, h]
  · obtain ⟨w, h, hl, hb⟩ := complete hf
    exact ⟨w, decide_eq_true ⟨hw, h⟩, by simpa using certificate_bound hl hb⟩

end MetaMathlibExt.Complexity.NPComplete.EvenLengthPath
