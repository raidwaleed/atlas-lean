/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPathsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.OfFn

/-!
# DIRECTED MAXIMUM LENGTH-BOUNDED DISJOINT PATHS belongs to NP

For a well-formed feasible instance, list the internal vertices of each of the chosen
paths in order. The direct arc contributes an empty row at most once. The other rows
start with distinct heads of input arcs, and each row consists of distinct arc heads.
This gives a cubic bound on the encoded length of this witness in terms of the length
of the canonical instance encoding, even when the graph is sparse.

The verifier checks well-formedness, the row count and pairwise separation on decoded
values. It restores the endpoints of each row to test for repeated vertices, check
consecutive pairs against the arc list and enforce the path length limit.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPaths

open DirectedTwoDisjointConnectingPaths (IsDirectedPath)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Input := DirectedMaximumLengthBoundedDisjointPathsInstance

/-! ### Certificates and their size -/

private def route (s t : ℕ) (p : List ℕ) := s :: (p ++ [t])

private def Good (E : List (ℕ × ℕ)) (s t k : ℕ) (p : List ℕ) : Prop :=
  IsDirectedPath E s t (route s t p) ∧ (route s t p).length ≤ k + 1

private def Separate (p q : List ℕ) : Prop :=
  p.Disjoint q ∧ ¬(p = [] ∧ q = [])

private theorem separate_symm {p q : List ℕ} (h : Separate p q) : Separate q p :=
  ⟨h.1.symm, fun e => h.2 e.symm⟩

private theorem separate_heads {p q : List ℕ} (h : Separate p q) : p.head? ≠ q.head? := by
  cases p <;> cases q <;> simp_all [Separate, List.disjoint_left]

private def Valid (i : Input) (ps : List (List ℕ)) : Prop :=
  ps.length = i.2.2.2.2.1 ∧ ps.Pairwise Separate ∧
    ∀ p ∈ ps, Good i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.2 p

private theorem feasible_iff {i : Input} (hw : WellFormed i) :
    DirectedMaximumLengthBoundedDisjointPathsFeasible i ↔ ∃ ps, Valid i ps := by
  obtain ⟨n, E, s, t, j, k⟩ := i
  have hst : s ≠ t := hw.2.2.2.1
  unfold DirectedMaximumLengthBoundedDisjointPathsFeasible Valid
  dsimp only
  constructor
  · rintro ⟨f, hi, hg, hd⟩
    have split (a : Fin j) : ∃ p, f a = route s t p := by
      obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp (hg a).1.1
      have he := (hg a).1.2.1
      rw [hl] at he ⊢
      cases l with
      | nil => exact (hst (Option.some.inj he)).elim
      | cons u l =>
        obtain ⟨p, hp⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_cons_cons ▸ he :
          (u :: l).getLast? = some t)
        exact ⟨p, congrArg (s :: ·) hp⟩
    choose g h using split
    refine ⟨List.ofFn g, List.length_ofFn, List.pairwise_ofFn.mpr ?_, ?_⟩
    · intro a b hab
      refine ⟨List.disjoint_left.mpr ?_, ?_⟩
      · intro v ha hb
        have hn := (hg a).1.2.2.1
        rw [h, route, List.nodup_cons, List.nodup_append] at hn
        have hv := hd a b hab.ne v (by simp [h, route, ha]) (by simp [h, route, hb])
        rcases hv with rfl | rfl
        · exact hn.1 (List.mem_append_left _ ha)
        · exact hn.2.2.2 _ ha _ (by simp) rfl
      · rintro ⟨ha, hb⟩
        exact hab.ne (hi (by rw [h a, h b, ha, hb]))
    · intro p hp
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
      simpa only [Good, ← h a] using hg a
  · rintro ⟨ps, rfl, hsep, hgood⟩
    have hs {a b : Fin ps.length} (hne : a ≠ b) : Separate (ps.get a) (ps.get b) := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hsep.rel_get_of_lt h
      · exact separate_symm (hsep.rel_get_of_lt h)
    refine ⟨fun a => route s t (ps.get a), ?_, fun a => hgood _ (ps.get_mem a), ?_⟩
    · intro a b he
      by_contra hne
      have heq := List.append_cancel_right (List.cons.inj he).2
      exact separate_heads (hs hne) (congrArg List.head? heq)
    · intro a b hne v ha hb
      simp [route] at ha hb
      exact ha.elim Or.inl fun h₁ => hb.elim Or.inl fun h₂ =>
        h₁.elim (fun h₃ => h₂.elim (fun h₄ => ((hs hne).1 h₃ h₄).elim) Or.inr) Or.inr

private theorem internal_subset {E : List (ℕ × ℕ)} {s t k : ℕ} {p : List ℕ}
    (h : Good E s t k p) : p ⊆ E.map Prod.snd := by
  have hc := h.1.2.2.2
  unfold route at hc
  clear h
  induction p generalizing s with
  | nil => simp
  | cons v p ih =>
    obtain ⟨ha, hb⟩ := List.isChain_cons_cons.mp hc
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_map.mpr ⟨(s, w), ha, rfl⟩
    · exact ih hb hw

private theorem cert_bound {i : Input} {ps : List (List ℕ)} (h : Valid i ps) :
    (bitEncode ps).length ≤ 8 * ((bitEncode i).length + 1) ^ 3 := by
  let N := (bitEncode i).length
  let E := i.2.1
  have hE : (bitEncode E).length ≤ N :=
    (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
  have he := (PolyRaw.length_le_encode_list E).trans hE
  obtain ⟨-, hs, hg⟩ := h
  have hrows : ps.length ≤ N + 1 := by
    have hd : (ps.map List.head?).Nodup := List.pairwise_map.mpr (hs.imp separate_heads)
    have hsub : ps.map List.head? ⊆ none :: (E.map Prod.snd).map some := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      cases p with
      | nil => exact List.mem_cons_self
      | cons u p =>
        exact List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨u, internal_subset (hg _ hp) List.mem_cons_self, rfl⟩)
    simpa using (hd.subperm hsub).length_le.trans (by simpa using Nat.succ_le_succ he :
      (none :: (E.map Prod.snd).map some).length ≤ N + 1)
  have hrow (p : List ℕ) (hp : p ∈ ps) : (bitEncode p).length ≤ N * (2 * N + 1) := by
    have hsub := internal_subset (hg p hp)
    have hd : p.Nodup := (List.nodup_cons.mp (hg p hp).1.2.2.1).2.of_append_left
    have hl : p.length ≤ N := (hd.subperm hsub).length_le.trans (by simpa using he)
    refine (PolyRaw.length_encode_list_le p N ?_).trans (Nat.mul_le_mul_right _ hl)
    intro v hv
    obtain ⟨e, hev, rfl⟩ := List.mem_map.mp (hsub hv)
    exact (PolyRaw.length_encode_snd_le e).trans ((PolyRaw.length_encode_mem_le hev).trans hE)
  refine (PolyRaw.length_encode_list_le ps _ hrow).trans ((Nat.mul_le_mul_right _ hrows).trans ?_)
  unfold N
  ring_nf
  omega

/-! ### The verifier on decoded paths -/

private def apart (p q : List ℕ) :=
  p.all (fun v => !decide (v ∈ q)) && !(p.isEmpty && q.isEmpty)

private def row (E : List (ℕ × ℕ)) (s t k : ℕ) (p : List ℕ) :=
  decide (route s t p).Nodup &&
    ((s :: p).zip (p ++ [t])).all (fun e => decide (e ∈ E)) &&
    decide ((route s t p).length ≤ k + 1)

private theorem chain_iff (E : List (ℕ × ℕ)) (s t : ℕ) (p : List ℕ) :
    (((s :: p).zip (p ++ [t])).all fun a => decide (a ∈ E)) = true ↔
      (route s t p).IsChain (fun a b => (a, b) ∈ E) := by
  induction p generalizing s with
  | nil => simp [route, List.isChain_cons_cons]
  | cons u p ih =>
    simp only [route, List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      decide_eq_true_eq, List.isChain_cons_cons]
    exact and_congr_right fun _ => ih u

private theorem row_iff (E : List (ℕ × ℕ)) (s t k : ℕ) (p : List ℕ) :
    row E s t k p = true ↔ Good E s t k p := by
  have hl : (s :: (p ++ [t])).getLast? = some t :=
    List.getLast?_eq_some_iff.mpr ⟨s :: p, rfl⟩
  rw [row, Bool.and_eq_true, Bool.and_eq_true, chain_iff]
  simp [Good, IsDirectedPath, route, hl]

private def check (z : Input × List (List ℕ)) : Bool :=
  let i := z.1
  let ps := z.2
  letI : Decidable (WellFormed i) := by unfold WellFormed; infer_instance
  decide (WellFormed i) && decide (ps.length = i.2.2.2.2.1) &&
    decide (ps.Pairwise fun p q => apart p q = true) &&
    ps.all (row i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.2)

private theorem check_iff (i : Input) (ps : List (List ℕ)) :
    check (i, ps) = true ↔ WellFormed i ∧ Valid i ps := by
  have ha : (fun p q => apart p q = true) = Separate := by
    funext p q
    simp only [apart, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, decide_eq_true_eq, List.isEmpty_iff, Separate, List.disjoint_left]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, ha, List.all_eq_true, row_iff,
    Valid, and_assoc]

attribute [local fun_prop] PolyRaw.le PolyRaw.zip PolyRaw.listPairwise in
private theorem polyCheck : PolyRaw check := by
  unfold check apart row route WellFormed
  simp only [Bool.decide_and, List.decide_forall_mem, ne_eq, decide_not, ← List.dedup_eq_self]
  fun_prop

/-- **DIRECTED MAXIMUM LENGTH-BOUNDED DISJOINT PATHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem directedMaximumLengthBoundedDisjointPaths_mem_NP :
    directedMaximumLengthBoundedDisjointPathsDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  have hi : PolyCanonical Input := polyCanonical_prod hc (polyCanonical_prod
    (polyCanonical_list (polyCanonical_prod hc hc)) (polyCanonical_prod hc
      (polyCanonical_prod hc (polyCanonical_prod hc hc))))
  have hi' : PolyDecodable Input := polyDecodable_prod hd (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod hd hd)) (polyDecodable_prod hd
      (polyDecodable_prod hd (polyDecodable_prod hd hd))))
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧
    DirectedMaximumLengthBoundedDisjointPathsFeasible i) hi hi'
    (polyCanonical_list (polyCanonical_list hc)) (polyDecodable_list (polyDecodable_list hd))
    ?_ polyCheck ?_ (Polynomial.C 8 * (Polynomial.X + 1) ^ 3) ?_
  · intro x
    cases hx : bitDecode (α := Input) x <;> simp [directedMaximumLengthBoundedDisjointPathsDec, hx]
  · intro i ps h
    obtain ⟨hw, hv⟩ := (check_iff i ps).mp h
    exact ⟨hw, (feasible_iff hw).mpr ⟨ps, hv⟩⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨ps, hv⟩ := (feasible_iff hw).mp hf
    exact ⟨ps, (check_iff i ps).mpr ⟨hw, hv⟩, by simpa using cert_bound hv⟩

end MetaMathlibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPaths
