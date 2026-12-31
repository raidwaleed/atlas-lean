/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AllKSimplicialRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Sparse neighbourhood labels for ALL-K-SIMPLICIAL GRAPH RECOGNITION

Each edge carries two labels. For `(u, v)` the first labels `v` in the neighbourhood of `u`,
the second labels `u` in the neighbourhood of `v`. Thus even a binary vertex count much larger
than the edge list costs nothing in the certificate. The verifier checks well-formedness of the
decoded graph and compares every ordered pair of incidences. Distinct neighbours of the same
centre with the same label must be adjacent.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AllKSimplicialRecognition

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Pair := ℕ × ℕ

-- `false` selects the given orientation, `true` its reverse.
private def side (d : Bool) (p : Pair) : ℕ := if d then p.2 else p.1

-- For two directed incidences, matching centres and labels require a clique edge
-- unless both point to the same neighbour.
private def Compatible (es : List Pair) (p : Pair × Pair) (d t : Bool) (q : Pair × Pair) : Prop :=
  side d p.1 = side t q.1 → side d p.2 = side t q.2 → side (!d) p.1 ≠ side (!t) q.1 →
    (side (!d) p.1, side (!t) q.1) ∈ es ∨ (side (!t) q.1, side (!d) p.1) ∈ es

private def Rules (k : ℕ) (es cs : List Pair) : Prop :=
  es.length = cs.length ∧ ∀ p ∈ es.zip cs, ∀ d : Bool, side d p.2 < k ∧
    ∀ t, ∀ q ∈ es.zip cs, Compatible es p d t q

private theorem labels_of_rules {k n : ℕ} {es cs : List Pair} (h : Rules k es cs) :
    AllKSimplicialRecognitionFeasible k (n, es) := by
  intro v
  have row (a : {a : Fin n // (Graph (n, es)).Adj v a}) :
      ∃ p ∈ es.zip cs, ∃ d : Bool, side d p.1 = v.val ∧ side (!d) p.1 = a.val.val := by
    have hm : (es.zip cs).map Prod.fst = es := List.map_fst_zip h.1.le
    have lift {e : Pair} (he : e ∈ es) : ∃ p ∈ es.zip cs, p.1 = e :=
      List.mem_map.mp (by rwa [hm] : e ∈ (es.zip cs).map Prod.fst)
    rcases a.property.2 with ha | ha
    · obtain ⟨p, hp, he⟩ := lift ha
      exact ⟨p, hp, false, congrArg Prod.fst he, congrArg Prod.snd he⟩
    · obtain ⟨p, hp, he⟩ := lift ha
      exact ⟨p, hp, true, congrArg Prod.snd he, congrArg Prod.fst he⟩
  choose p hp d hv ha using row
  refine ⟨fun a => ⟨side (d a) (p a).2, (h.2 _ (hp a) (d a)).1⟩, ?_⟩
  intro a b hab hc
  have hne : a.val ≠ b.val := fun e => hab (Subtype.ext e)
  refine ⟨hne, ?_⟩
  have hr := (h.2 _ (hp a) (d a)).2 (d b) _ (hp b) ((hv a).trans (hv b).symm)
    (congrArg Fin.val hc)
  rw [ha a, ha b] at hr
  exact hr (fun e => hne (Fin.ext e))

private theorem rules_of_labels {k n : ℕ} {es : List Pair} (hw : WellFormed (n, es))
    (hf : AllKSimplicialRecognitionFeasible k (n, es)) : ∃ cs, Rules k es cs := by
  classical
  unfold AllKSimplicialRecognitionFeasible IsAllKSimplicial at hf
  choose c hc using hf
  let f (v a : ℕ) : ℕ :=
    if hv : v < n then if ha : a < n then
      if h : (Graph (n, es)).Adj ⟨v, hv⟩ ⟨a, ha⟩ then
        (c ⟨v, hv⟩ ⟨⟨a, ha⟩, h⟩).val else 0
    else 0 else 0
  let g (e : Pair) := (f e.1 e.2, f e.2 e.1)
  have incident (e : Pair) (he : e ∈ es) (d : Bool) :
      ∃ (v : Fin n) (a : {a : Fin n // (Graph (n, es)).Adj v a}),
        side d e = v.val ∧ side (!d) e = a.val.val ∧ side d (g e) = (c v a).val := by
    obtain ⟨hu, hv, hne, -⟩ := hw.2 e he
    let u : Fin n := ⟨e.1, hu⟩
    let v : Fin n := ⟨e.2, hv⟩
    have h : (Graph (n, es)).Adj u v := ⟨fun eq => hne (congrArg Fin.val eq), Or.inl he⟩
    cases d
    · refine ⟨u, ⟨v, h⟩, rfl, rfl, ?_⟩
      simp [side, g, f, hu, hv, h, u, v]
    · refine ⟨v, ⟨u, h.symm⟩, rfl, rfl, ?_⟩
      simp [side, g, f, hu, hv, h.symm, u, v]
  refine ⟨es.map g, by simp, ?_⟩
  have hz : es.zip (es.map g) = es.map fun e => (e, g e) := by
    simpa using (List.zip_map' (f := id) (g := g) (l := es))
  rw [hz]
  intro p hp d
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  obtain ⟨v, a, hv, ha, hca⟩ := incident e he d
  refine ⟨hca.symm ▸ (c v a).isLt, ?_⟩
  intro t q hq
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hq
  obtain ⟨u, b, hu, hb, hcb⟩ := incident e' he' t
  dsimp only [Compatible]
  rw [hv, hu, ha, hb, hca, hcb]
  intro hcenter heq hne
  obtain rfl := Fin.ext hcenter
  exact (hc v a b (fun eq => hne (congrArg (fun x => x.val.val) eq)) (Fin.ext heq)).2

private def verify (k : ℕ) (z : AllKSimplicialRecognitionInstance × List Pair) : Bool :=
  @decide (WellFormed z.1 ∧ Rules k z.1.2 z.2)
    (by unfold WellFormed Rules Compatible; infer_instance)

attribute [local fun_prop] PolyRaw.zip in
private theorem polyVerify (k : ℕ) : PolyRaw (verify k) := by
  have directions (P : Bool → Prop) [inst : DecidablePred P] :
      decide (∀ d, P d) = [false, true].all fun d => decide (P d) := by
    simp [Bool.forall_bool]
  unfold verify WellFormed Rules Compatible
  simp only [↓Bool.decide_and, ↓List.decide_forall_mem, ↓directions, ← List.dedup_eq_self,
    ne_eq, decide_not, ↓decide_implies, dite_eq_ite, ite_not, ↓Bool.decide_or, side]
  fun_prop

/-- **ALL-K-SIMPLICIAL GRAPH RECOGNITION belongs to NP for every fixed `k : ℕ`.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem allKSimplicialRecognition_mem_NP (k : ℕ) :
    allKSimplicialRecognitionDec k ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (polyCanonical_prod polyCanonical_nat hc)
    (polyDecodable_prod polyDecodable_nat hd) hc hd
    (P := fun i => WellFormed i ∧ AllKSimplicialRecognitionFeasible k i) ?_ (polyVerify k) ?_
    (Polynomial.X * Polynomial.C (2 * (bitEncode (k, k)).length + 1)) ?_
  · intro x
    cases hx : bitDecode (α := AllKSimplicialRecognitionInstance) x <;>
      simp [allKSimplicialRecognitionDec, hx]
  · rintro ⟨n, es⟩ cs h
    simp only [verify, decide_eq_true_eq] at h
    exact ⟨h.1, labels_of_rules h.2⟩
  · rintro ⟨n, es⟩ ⟨hw, hf⟩
    obtain ⟨cs, hr⟩ := rules_of_labels hw hf
    refine ⟨cs, ?_, ?_⟩
    · simp only [verify, decide_eq_true_eq]
      exact ⟨hw, hr⟩
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    refine (PolyRaw.length_encode_list_le cs (bitEncode (k, k)).length ?_).trans ?_
    · intro c hm
      have hm' : c ∈ (es.zip cs).map Prod.snd := by rwa [List.map_snd_zip hr.1.ge]
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm'
      have h₁ := PolyRaw.length_encode_nat_mono (hr.2 p hp false).1.le
      have h₂ := PolyRaw.length_encode_nat_mono (hr.2 p hp true).1.le
      simp only [PolyRaw.length_encode_prod]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ h₁) _) h₂
    · rw [← hr.1]
      exact Nat.mul_le_mul_right _ ((PolyRaw.length_le_encode_list es).trans
        (PolyRaw.length_encode_snd_le (n, es)))

end MetaMathlibExt.Complexity.NPComplete.AllKSimplicialRecognition
