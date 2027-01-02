/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FixedPointFreeInvolutionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.NumberTheory.DivisorCountParity
import Mathlib.Tactic.Linarith

/-!
# FIXED-POINT-FREE AUTOMORPHISM OF ORDER 2 belongs to NP

The binary vertex count can be exponentially larger than the input. A certificate lists
swaps covering the edge endpoints, not a permutation of all vertices. Each listed edge must
map to a listed edge in one of the two orientations. The vertices left over are isolated:
when the vertex count is even they can be paired by reversing a finite enumeration. The count
must also be positive, since the permutation on no vertices has order one.

The verifier checks `WellFormed` and `Valid` on decoded values and requires a positive even
vertex count. The shared `mem_NP_of_polyRaw` theorem handles decoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FixedPointFreeInvolution

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Pairs := List (ℕ × ℕ)

/-- A partial matching, recorded in both directions, that sends every edge to an edge.
Repeated records cause no ambiguity because each argument has a unique image. -/
private def Valid (E P : Pairs) : Prop :=
  (∀ p ∈ P, p.1 ≠ p.2 ∧ (p.2, p.1) ∈ P ∧ ∀ q ∈ P, p.1 = q.1 → p.2 = q.2) ∧
  ∀ e ∈ E, ∃ d ∈ E, ((e.1, d.1) ∈ P ∧ (e.2, d.2) ∈ P) ∨
    ((e.1, d.2) ∈ P ∧ (e.2, d.1) ∈ P)

/-- Extend a partial matching on an even number of vertices by pairing the complement. -/
private theorem extendMatching {n : ℕ} (hn : Even n) (R : Fin n → Fin n → Prop)
    (hs : ∀ x y, R x y → R y x) (hne : ∀ x y, R x y → x ≠ y)
    (hu : ∀ x y z, R x y → R x z → y = z) :
    ∃ f : Fin n → Fin n, Function.Involutive f ∧ (∀ x, f x ≠ x) ∧ ∀ x y, R x y → f x = y := by
  classical
  let D (x) := ∃ y, R x y
  let g (x : Subtype D) : Subtype D := ⟨x.property.choose, x, hs _ _ x.property.choose_spec⟩
  have hg (x : Subtype D) : R x (g x) := x.property.choose_spec
  have hgg (x : Subtype D) : g (g x) = x :=
    Subtype.ext (hu _ _ _ (hg (g x)) (hs _ _ (hg x)))
  have hd : Even (Fintype.card (Subtype D)) := by
    rw [← Finset.card_univ]
    exact Finset.even_card_of_involution (f := g) (fun _ _ => Finset.mem_univ _)
      (fun x _ => hgg x) (fun x _ h => hne _ _ (hg x) (congrArg Subtype.val h.symm))
  let C := {x // ¬ D x}
  have hc : Even (Fintype.card C) := by
    rw [Fintype.card_subtype_compl D, Fintype.card_fin]
    exact hn.tsub hd
  let e := Fintype.equivFin C
  let r (x : C) := e.symm (e x).rev
  have hrr (x : C) : r (r x) = x := by simp [r]
  have hr (x : C) : r x ≠ x := by
    intro h
    have hval := congrArg Fin.val (e.symm_apply_eq.mp h)
    rw [Fin.val_rev] at hval
    rw [Nat.even_iff] at hc
    omega
  let f (x : Fin n) := if h : D x then (g ⟨x, h⟩).val else (r ⟨x, h⟩).val
  have fd (x : Subtype D) : f x = (g x).val := dite_eq_left x.property
  have fc (x : C) : f x = (r x).val := dite_eq_right x.property
  refine ⟨f, fun x => ?_, fun x => ?_, fun x y h => ?_⟩
  · by_cases h : D x
    · rw [fd ⟨x, h⟩, fd, hgg]
    · rw [fc ⟨x, h⟩, fc, hrr]
  · by_cases h : D x
    · rw [fd ⟨x, h⟩]
      exact (hne _ _ (hg ⟨x, h⟩)).symm
    · rw [fc ⟨x, h⟩]
      exact fun he => hr ⟨x, h⟩ (Subtype.ext he)
  · rw [fd ⟨x, y, h⟩]
    exact hu _ _ _ (hg ⟨x, y, h⟩) h

private theorem soundMatching {n : ℕ} {E P : Pairs} (hw : WellFormed (n, E))
    (hp : 0 < n) (hn : Even n) (hv : Valid E P) : FixedPointFreeInvolutionFeasible (n, E) := by
  let R (x y : Fin n) := (x.val, y.val) ∈ P
  obtain ⟨f, hi, hf, he⟩ := extendMatching hn R (fun _ _ h => (hv.1 _ h).2.1)
    (fun _ _ h hxy => (hv.1 _ h).1 (congrArg Fin.val hxy))
    (fun _ _ _ h k => Fin.ext ((hv.1 _ h).2.2 _ k rfl))
  have mapped (x y : Fin n) (h : (x.val, y.val) ∈ E) :
      ((f x).val, (f y).val) ∈ E ∨ ((f y).val, (f x).val) ∈ E := by
    obtain ⟨d, hd, hor⟩ := hv.2 _ h
    obtain ⟨ha, hb, -⟩ := hw.2 _ hd
    rcases hor with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [he x ⟨d.1, ha⟩ h₁, he y ⟨d.2, hb⟩ h₂]
      exact Or.inl hd
    · rw [he x ⟨d.2, hb⟩ h₁, he y ⟨d.1, ha⟩ h₂]
      exact Or.inr hd
  have adj (x y : Fin n) (h : (Graph (n, E)).Adj x y) : (Graph (n, E)).Adj (f x) (f y) :=
    ⟨hi.injective.ne h.1, h.2.elim (mapped x y) fun k => (mapped y x k).symm⟩
  let σ : Graph (n, E) ≃g Graph (n, E) :=
    { toEquiv := hi.toPerm f
      map_rel_iff' := fun {x y} => ⟨fun h => by simpa only [hi x, hi y] using adj (f x) (f y) h,
        adj x y⟩ }
  refine ⟨σ, orderOf_eq_prime ?_ ?_, hf⟩
  · rw [pow_two]
    exact RelIso.ext hi
  · exact fun h => hf ⟨0, hp⟩ (DFunLike.congr_fun h ⟨0, hp⟩)

/-- Four records per edge suffice: each endpoint and its partner, in both directions. -/
private theorem shortMatching {n : ℕ} {E : Pairs} (hw : WellFormed (n, E))
    (hf : FixedPointFreeInvolutionFeasible (n, E)) :
    0 < n ∧ Even n ∧ ∃ P : Pairs, Valid E P ∧ P.length = 4 * E.length ∧
      ∀ p ∈ P, p.1 < n ∧ p.2 < n := by
  obtain ⟨σ, hσ, hm⟩ := hf
  obtain ⟨hsq, hne⟩ := orderOf_eq_prime_iff.mp hσ
  rw [pow_two] at hsq
  have hi (x : Fin n) : σ (σ x) = x := DFunLike.congr_fun hsq x
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    exact hne (RelIso.ext fun x => by have := x.isLt; change x.val < n at this; omega)
  · simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.even_card_of_involution (s := Finset.univ) (f := fun x : Fin n => σ x)
        (fun _ _ => Finset.mem_univ _) (fun x _ => hi x) (fun x _ => hm x)
  let t (a : ℕ) := if h : a < n then (σ ⟨a, h⟩).val else a
  have ht (x : Fin n) : t x.val = (σ x).val := dite_eq_left x.isLt
  let V := E.map Prod.fst ++ E.map Prod.snd
  let L := V.map (fun a => (a, t a))
  let P := L ++ L.map Prod.swap
  have hl (p : ℕ × ℕ) (h : p ∈ L) : ∃ x : Fin n, p = (x.val, (σ x).val) := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    have hlt : a < n := by
      rcases List.mem_append.mp ha with h | h
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact (hw.2 e he).1
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact (hw.2 e he).2.1
    exact ⟨⟨a, hlt⟩, Prod.ext rfl (ht ⟨a, hlt⟩)⟩
  have hp (p : ℕ × ℕ) (h : p ∈ P) : ∃ x : Fin n, p = (x.val, (σ x).val) ∧ p.swap ∈ P := by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨x, hx⟩ := hl p h
      exact ⟨x, hx, List.mem_append.mpr (Or.inr (List.mem_map_of_mem h))⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      obtain ⟨x, rfl⟩ := hl q hq
      exact ⟨σ x, by rw [hi]; rfl, List.mem_append.mpr (Or.inl hq)⟩
  refine ⟨P, ⟨?_, ?_⟩, by simp [P, L, V]; omega, ?_⟩
  · intro p h
    obtain ⟨x, rfl, hs⟩ := hp p h
    refine ⟨fun eq => hm x (Fin.ext eq.symm), hs, fun q hq eq => ?_⟩
    obtain ⟨y, rfl, -⟩ := hp q hq
    exact congrArg (fun a => (σ a).val) (Fin.ext eq)
  · intro e he
    obtain ⟨ha, hb, hab, -⟩ := hw.2 e he
    let x : Fin n := ⟨e.1, ha⟩
    let y : Fin n := ⟨e.2, hb⟩
    have adj : (Graph (n, E)).Adj x y := ⟨fun eq => hab (congrArg Fin.val eq), Or.inl he⟩
    have mem (z : Fin n) (hz : z.val ∈ V) : (z.val, (σ z).val) ∈ P := by
      rw [← ht z]
      exact List.mem_append.mpr (Or.inl (List.mem_map_of_mem hz))
    have hx := mem x (List.mem_append.mpr (Or.inl (List.mem_map_of_mem he)))
    have hy := mem y (List.mem_append.mpr (Or.inr (List.mem_map_of_mem he)))
    rcases (σ.map_adj_iff.mpr adj).2 with h | h
    · exact ⟨_, h, Or.inl ⟨hx, hy⟩⟩
    · exact ⟨_, h, Or.inr ⟨hx, hy⟩⟩
  · intro p h
    obtain ⟨x, rfl, -⟩ := hp p h
    exact ⟨x.isLt, (σ x).isLt⟩

/-! ### Verification on decoded values -/

private def check (z : FixedPointFreeInvolutionInstance × Pairs) : Bool :=
  @decide (WellFormed z.1 ∧ 0 < z.1.1 ∧ Even z.1.1 ∧ Valid z.1.2 z.2)
    (by unfold WellFormed Valid; infer_instance)

attribute [local fun_prop] BinaryNatGcd.mod2

private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [WellFormed, Valid, Nat.even_iff, ← List.dedup_eq_self, ne_eq,
    List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or, decide_not]
  simp only [Decidable.imp_iff_not_or, Bool.decide_or, decide_not]
  fun_prop

private theorem matchingLength {n : ℕ} {E P : Pairs} (hl : P.length = 4 * E.length)
    (hr : ∀ p ∈ P, p.1 < n ∧ p.2 < n) :
    (bitEncode P).length ≤ 6 * (bitEncode (n, E)).length ^ 2 := by
  have row (p : ℕ × ℕ) (hp : p ∈ P) : (bitEncode p).length ≤ 3 * (bitEncode n).length + 1 := by
    rw [PolyRaw.length_encode_prod]
    have := PolyRaw.length_encode_nat_mono (hr p hp).1.le
    have := PolyRaw.length_encode_nat_mono (hr p hp).2.le
    omega
  refine (PolyRaw.length_encode_list_le P _ row).trans ?_
  rw [hl, PolyRaw.length_encode_prod]
  have he := PolyRaw.length_le_encode_list E
  nlinarith [Nat.mul_le_mul_left (bitEncode n).length he]

/-- **FIXED-POINT-FREE AUTOMORPHISM OF ORDER 2 belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem fixedPointFreeInvolution_mem_NP :
    fixedPointFreeInvolutionDec ∈ Cslib.Complexity.NP := by
  have pc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have pd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ FixedPointFreeInvolutionFeasible i)
    (polyCanonical_prod polyCanonical_nat pc) (polyDecodable_prod polyDecodable_nat pd) pc pd
    (fun x => ?_) polyCheck ?_ (Polynomial.C 6 * Polynomial.X ^ 2) ?_
  · unfold fixedPointFreeInvolutionDec
    cases bitDecode (α := FixedPointFreeInvolutionInstance) x <;> simp
  · rintro ⟨n, E⟩ P h
    simp only [check, decide_eq_true_eq] at h
    obtain ⟨hw, hp, hn, hv⟩ := h
    exact ⟨hw, soundMatching hw hp hn hv⟩
  · rintro ⟨n, E⟩ ⟨hw, hf⟩
    obtain ⟨hp, hn, P, hv, hl, hr⟩ := shortMatching hw hf
    refine ⟨P, ?_, by simpa using matchingLength hl hr⟩
    simp only [check, decide_eq_true_eq]
    exact ⟨hw, hp, hn, hv⟩

end MetaMathlibExt.Complexity.NPComplete.FixedPointFreeInvolution
