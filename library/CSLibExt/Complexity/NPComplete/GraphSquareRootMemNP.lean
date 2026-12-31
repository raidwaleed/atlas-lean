/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphSquareRootDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# GRAPH SQUARE ROOT belongs to NP

Every edge of a square root is an edge of the input graph. The witness therefore lists
only edges from the input, in both directions. Check symmetry, inclusion, closure of paths
of length two with distinct endpoints into the input, and coverage of every input edge.
No loop ranges over the binary-encoded number of vertices. The verifier also checks that
the input is well formed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphSquareRoot

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Arcs := List (ℕ × ℕ)

-- The list `E` contains the edge between `a` and `b` in some direction.
private abbrev Linked (E : Arcs) (a b : ℕ) : Prop := (a, b) ∈ E ∨ (b, a) ∈ E

-- `i` is well formed, and `F` lists the edges of a square root of its graph, in both directions.
private def check (i : GraphSquareRootInstance) (F : Arcs) : Bool :=
  letI : Decidable (WellFormed i) := by unfold WellFormed; infer_instance
  decide (WellFormed i ∧
    (∀ p ∈ F, (Linked i.2 p.1 p.2 ∧ (p.2, p.1) ∈ F) ∧
      ∀ q ∈ F, (p.2 ≠ q.1 ∨ p.1 = q.2) ∨ Linked i.2 p.1 q.2) ∧
    ∀ e ∈ i.2, ∃ p ∈ F, e.1 = p.1 ∧ (p.2 = e.2 ∨ (p.2, e.2) ∈ F))

private theorem sound {n : ℕ} {E F : Arcs} (h : check (n, E) F = true) :
    WellFormed (n, E) ∧ GraphSquareRootFeasible (n, E) := by
  simp only [check, decide_eq_true_eq] at h
  obtain ⟨hw, hc⟩ := h
  have bounds {a b : ℕ} (h : (a, b) ∈ F) : a < n ∧ b < n ∧ a ≠ b := by
    rcases (hc.1 _ h).1.1 with he | he
    · obtain ⟨ha, hb, hne, -⟩ := hw.2 _ he
      exact ⟨ha, hb, hne⟩
    · obtain ⟨hb, ha, hne, -⟩ := hw.2 _ he
      exact ⟨ha, hb, hne.symm⟩
  let H := Cslib.Complexity.Karp.edgeGraph n F
  have adj (u v : Fin n) : H.Adj u v ↔ (u.val, v.val) ∈ F := by
    change (u ≠ v ∧ ((u.val, v.val) ∈ F ∨ (v.val, u.val) ∈ F)) ↔ _
    exact ⟨fun h => h.2.elim id fun hr => (hc.1 _ hr).1.2,
      fun h => ⟨fun he => (bounds h).2.2 (congrArg Fin.val he), Or.inl h⟩⟩
  have cover (u v : Fin n) (hne : u ≠ v) (he : (u.val, v.val) ∈ E) : H.square.Adj u v := by
    obtain ⟨⟨a, b⟩, hp, ha, hb⟩ := hc.2 _ he
    change u.val = a at ha
    subst a
    refine ⟨hne, ?_⟩
    rcases hb with hb | hb
    · change b = v.val at hb
      subst b
      exact Or.inl ((adj u v).2 hp)
    · let w : Fin n := ⟨b, (bounds hp).2.1⟩
      exact Or.inr ⟨w, (adj u w).2 hp, (adj w v).2 hb⟩
  refine ⟨hw, H, ?_⟩
  ext u v
  change H.square.Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E)
  constructor
  · rintro ⟨hne, h | ⟨w, h₁, h₂⟩⟩
    · exact ⟨hne, (hc.1 _ ((adj u v).1 h)).1.1⟩
    · have h := (hc.1 _ ((adj u w).1 h₁)).2 _ ((adj w v).1 h₂)
      exact ⟨hne, h.resolve_left fun bad =>
        bad.elim (fun hn => hn rfl) (fun he => hne (Fin.ext he))⟩
  · rintro ⟨hne, he | he⟩
    · exact cover u v hne he
    · exact (cover v u hne.symm he).symm

private theorem complete {n : ℕ} {E : Arcs} (hw : WellFormed (n, E))
    (hf : GraphSquareRootFeasible (n, E)) :
    ∃ F : Arcs, F.Sublist (E ++ E.map Prod.swap) ∧ check (n, E) F = true := by
  classical
  obtain ⟨H, hH⟩ := hf
  let F := (E ++ E.map Prod.swap).filter fun p =>
    decide (∃ u v : Fin n, u.val = p.1 ∧ v.val = p.2 ∧ H.Adj u v)
  have input (u v : Fin n) : H.square.Adj u v ↔
      u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) := by rw [hH]; rfl
  have mem {u v : Fin n} (h : H.Adj u v) : (u.val, v.val) ∈ F := by
    refine List.mem_filter.mpr ⟨List.mem_append.mpr ?_, decide_eq_true ⟨u, v, rfl, rfl, h⟩⟩
    exact ((input u v).mp ⟨h.ne, Or.inl h⟩).2.imp_right fun hr =>
      List.mem_map.mpr ⟨(v.val, u.val), hr, rfl⟩
  have of_mem {p} (hp : p ∈ F) : ∃ u v : Fin n, p = (u.val, v.val) ∧ H.Adj u v := by
    obtain ⟨u, v, hu, hv, h⟩ := of_decide_eq_true (List.mem_filter.mp hp).2
    exact ⟨u, v, Prod.ext hu.symm hv.symm, h⟩
  refine ⟨F, List.filter_sublist, ?_⟩
  simp only [check, decide_eq_true_eq]
  refine ⟨hw, ?_, ?_⟩
  · intro p hp
    obtain ⟨u, v, rfl, huv⟩ := of_mem hp
    refine ⟨⟨((input u v).mp ⟨huv.ne, Or.inl huv⟩).2, mem huv.symm⟩, ?_⟩
    intro q hq
    obtain ⟨w, z, rfl, hwz⟩ := of_mem hq
    by_cases h : v = w
    · subst w
      by_cases hz : u = z
      · exact Or.inl (Or.inr (congrArg Fin.val hz))
      · exact Or.inr ((input u z).mp ⟨hz, Or.inr ⟨v, huv, hwz⟩⟩).2
    · exact Or.inl (Or.inl fun he => h (Fin.ext he))
  · intro e he
    obtain ⟨ha, hb, hne, -⟩ := hw.2 e he
    let u : Fin n := ⟨e.1, ha⟩
    let v : Fin n := ⟨e.2, hb⟩
    have h := (input u v).mpr ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    rcases h.2 with h | ⟨w, h₁, h₂⟩
    · exact ⟨_, mem h, rfl, Or.inl rfl⟩
    · exact ⟨_, mem h₁, rfl, Or.inr (mem h₂)⟩

private theorem length_encode_swap_le (E : Arcs) :
    (bitEncode (E ++ E.map Prod.swap)).length ≤ 3 * (bitEncode E).length := by
  rw [PolyRaw.encode_append, List.length_append]
  suffices h : (bitEncode (E.map Prod.swap)).length ≤ 2 * (bitEncode E).length by omega
  induction E with
  | nil => exact Nat.zero_le _
  | cons e E ih =>
    simp only [List.map_cons, length_bitEncode_cons, length_bitEncode_prod, Prod.fst_swap,
      Prod.snd_swap]
    omega

/-- **GRAPH SQUARE ROOT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem graphSquareRoot_mem_NP :
    graphSquareRootDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ GraphSquareRootFeasible i)
    (V := fun z => check z.1 z.2) (polyCanonical_prod polyCanonical_nat hc)
    (polyDecodable_prod polyDecodable_nat hd) hc hd (fun x => ?_) ?_ (fun _ _ => sound)
    (3 * Polynomial.X) ?_
  · cases h : bitDecode (α := GraphSquareRootInstance) x <;> simp [graphSquareRootDec, h]
  · unfold check WellFormed
    simp only [← List.dedup_eq_self, List.decide_forall_mem, List.decide_exists_mem,
      Bool.decide_and, Bool.decide_or, ne_eq, decide_not]
    fun_prop
  · rintro i ⟨hw, hf⟩
    obtain ⟨F, hs, hF⟩ := complete hw hf
    have h₁ := (length_bitEncode_sublist hs).trans (length_encode_swap_le i.2)
    have h₂ := length_bitEncode_prod i
    refine ⟨F, hF, ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega

end MetaMathlibExt.Complexity.NPComplete.GraphSquareRoot
