/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianPathCubicDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# HAMILTONIAN PATH on cubic graphs belongs to NP

As in `CSLibExt.Complexity.NPComplete.DirectedHamiltonianPathMemNP`, a certificate lists the
vertices in path order. The check `check` runs on the decoded instance and certificate and compares
the list with its tail, so it needs no end marker. All its loops run over the edge list and the
certificate, never up to the vertex count, which is written in binary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubic

open MetaMathlibExt BitstringEncoding HamiltonianPathUndirected
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The test that `a` and `b` are distinct and that `es` lists `(a, b)` or `(b, a)`. -/
private def linked (es : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  !decide (a = b) && (decide ((a, b) ∈ es) || decide ((b, a) ∈ es))

/-- The check of a list `p` of numbers against an instance `i = (n, E)`: `i` is well formed, `p`
has no repetition, has length `n` and only entries below `n`, every entry of `p` is linked by `E` to
exactly three entries of `p`, and any two consecutive entries of `p` are linked by `E`. -/
private def check (i : HamiltonianPathUndirectedInstance) (p : List ℕ) : Bool :=
  letI : Decidable (WellFormed i) := by unfold WellFormed; infer_instance
  decide (WellFormed i ∧ p.Nodup ∧ p.length = i.1 ∧ (∀ a ∈ p, a < i.1) ∧
    (∀ a ∈ p, (p.filter (linked i.2 a)).length = 3) ∧ ∀ e ∈ p.zip p.tail, linked i.2 e.1 e.2)

attribute [local fun_prop] PolyRaw.zip PolyRaw.tail in
private theorem polyCheck :
    PolyRaw fun z : HamiltonianPathUndirectedInstance × List ℕ => check z.1 z.2 := by
  unfold check WellFormed linked
  simp only [Bool.decide_and, Bool.decide_eq_true, decide_not, ne_eq, List.decide_forall_mem,
    ← List.dedup_eq_self]
  fun_prop

private theorem linked_iff {n : ℕ} {es : List (ℕ × ℕ)} {a b : Fin n} :
    linked es a b = true ↔ (Graph (n, es)).Adj a b := by
  change _ ↔ a ≠ b ∧ ((a.val, b.val) ∈ es ∨ (b.val, a.val) ∈ es)
  simp [linked, Fin.val_inj]

/-- A list of vertices passes the check exactly when the instance is well formed and cubic and the
list is a Hamiltonian path of its graph. -/
private theorem check_iff {n : ℕ} {es : List (ℕ × ℕ)} {l : List (Fin n)} :
    check (n, es) (l.map Fin.val) = true ↔ CubicWellFormed (n, es) ∧ l.Nodup ∧ l.length = n ∧
      (∀ v, v ∈ l) ∧ l.IsChain (Graph (n, es)).Adj := by
  classical
  have hs : (∀ e ∈ (l.map Fin.val).zip (l.map Fin.val).tail, linked es e.1 e.2 = true) ↔
      l.IsChain (Graph (n, es)).Adj := by
    induction l using List.twoStepInduction <;> simp_all [linked_iff]
  have hr (hd : l.Nodup) (hm : ∀ v, v ∈ l) :
      (∀ a ∈ l.map Fin.val, ((l.map Fin.val).filter (linked es a)).length = 3) ↔
        (Graph (n, es)).IsRegularOfDegree 3 := by
    simp only [List.forall_mem_map, hm, true_imp_iff, SimpleGraph.IsRegularOfDegree]
    refine forall_congr' fun v => Eq.congr_left ?_
    rw [List.filter_map, List.length_map, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← List.toFinset_card_of_nodup (hd.filter _)]
    exact congrArg _ (Finset.ext fun w => by simp [hm, linked_iff])
  simp only [check, decide_eq_true_eq, hs, List.nodup_map_iff Fin.val_injective, List.length_map]
  constructor
  · rintro ⟨hw, hd, hl, -, h3, hp⟩
    have hm (v : Fin n) : v ∈ l := ((hd.subperm fun v _ => List.mem_finRange v).perm_of_length_le
      (by simp [hl])).mem_iff.mpr (List.mem_finRange v)
    exact ⟨⟨hw, (hr hd hm).mp h3⟩, hd, hl, hm, hp⟩
  · rintro ⟨⟨hw, h3⟩, hd, hl, hm, hp⟩
    exact ⟨hw, hd, hl, by simp, (hr hd hm).mpr h3, hp⟩

/-- In a well-formed cubic instance every vertex is an endpoint of a listed edge, so the vertex
count is at most twice the length of the edge list. -/
private theorem order_le {n : ℕ} {es : List (ℕ × ℕ)} (h : CubicWellFormed (n, es)) :
    n ≤ 2 * es.length := by
  classical
  have hsub : List.range n ⊆ es.map Prod.fst ++ es.map Prod.snd := by
    intro j hj
    obtain ⟨w, -, hw⟩ := ((Graph (n, es)).degree_pos_iff_exists_adj ⟨j, List.mem_range.mp hj⟩).mp
      (by rw [h.2]; decide)
    exact List.mem_append.mpr (hw.imp (List.mem_map_of_mem (f := Prod.fst))
      (List.mem_map_of_mem (f := Prod.snd)))
  simpa [two_mul] using (List.nodup_range.subperm hsub).length_le

/-- **HAMILTONIAN PATH on cubic graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem hamiltonianPathCubic_mem_NP :
    hamiltonianPathCubicDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => CubicWellFormed i ∧ HamiltonianPathUndirectedFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat) (fun x => ?_)
    polyCheck (fun ⟨n, es⟩ p h => ?_) (2 * Polynomial.X * (2 * Polynomial.X + 1))
    fun ⟨n, es⟩ ⟨hw, l, hd, hl, hm, hs⟩ => ?_
  · cases hx : bitDecode (α := HamiltonianPathUndirectedInstance) x <;>
      simp [hamiltonianPathCubicDec, hx]
  · have hb : ∀ a ∈ p, a < n := by
      simp only [check, decide_eq_true_eq] at h
      exact h.2.2.2.1
    lift p to List (Fin n) using hb with l
    obtain ⟨hw, hd, hl, hm, hs⟩ := check_iff.mp h
    exact ⟨hw, l, hd, hl, hm, List.isChain_iff_getElem.mp hs⟩
  · refine ⟨l.map Fin.val, check_iff.mpr ⟨hw, hd, hl, hm, List.isChain_iff_getElem.mpr hs⟩, ?_⟩
    have hE := (PolyRaw.length_le_encode_list es).trans (PolyRaw.length_encode_snd_le (n, es))
    have hn := order_le hw
    have hN := PolyRaw.length_encode_fst_le (n, es)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    refine (PolyRaw.length_encode_list_le _ _ fun a ha => ?_).trans
      (Nat.mul_le_mul_right _ (by rw [List.length_map, hl]; omega))
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    exact (PolyRaw.length_encode_nat_mono v.isLt.le).trans hN

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubic
