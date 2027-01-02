/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# DOMINATING SET for split graphs belongs to NP

For a yes-instance, we list the clique vertices that occur on edges and a directed star
forest: one arc from each vertex **outside** the dominating set to a neighbour in it.
Thus even when the binary vertex count is large we need not list isolated vertices. The
number of vertices in the dominating set is the vertex count minus the number of arcs.

The verifier checks the input edges and forest arcs directly on the decoded lists.
The SAT reduction is proved separately in `CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open DominatingSet (Graph DominatingSetInstance DominatingSetFeasible)

private abbrev Edges := List (ℕ × ℕ)

/-- Clique entries and the arcs of the star forest. -/
private abbrev Certificate := List ℕ × Edges

/-- The clique meets every edge. Arcs belong to the graph in either orientation, have
consistent targets for each source, and never point to another source. -/
private def StructureOK (E : Edges) (C : List ℕ) (F : Edges) : Prop :=
  (∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C) ∧
  (∀ a ∈ C, ∀ b ∈ C, a = b ∨ (a, b) ∈ E ∨ (b, a) ∈ E) ∧
  (∀ p ∈ F, p ∈ E ∨ p.swap ∈ E) ∧
  ∀ p ∈ F, ∀ q ∈ F, p.2 ≠ q.1 ∧ (p.1 = q.1 → p.2 = q.2)

private theorem recover {n k : ℕ} {E F : Edges} {C : List ℕ}
    (hf : DominatingSet.WellFormed (n, F, k))
    (hb : n ≤ k + F.length) (h : StructureOK E C F) :
    IsSplitGraph (Graph (n, E, k)) ∧ DominatingSetFeasible (n, E, k) := by
  obtain ⟨hit, clique, sub, stars⟩ := h
  constructor
  · let D := Finset.univ.filter fun v : Fin n => v.val ∈ C
    have mem (v : Fin n) : v ∈ D ↔ v.val ∈ C := by simp [D]
    refine ⟨D, ?_, ?_⟩
    · intro u hu v hv hne
      exact ⟨hne, (clique _ ((mem u).mp hu) _ ((mem v).mp hv)).resolve_left
        (fun eq => hne (Fin.ext eq))⟩
    · intro u hu v hv _ adj
      have nu := mt (mem u).mpr (Finset.mem_compl.mp hu)
      have nv := mt (mem v).mpr (Finset.mem_compl.mp hv)
      rcases adj.2 with e | e
      · exact (hit _ e).elim nu nv
      · exact (hit _ e).elim nv nu
  · let T := Finset.univ.filter fun v : Fin n => v.val ∈ F.map Prod.fst
    have mem (v : Fin n) : v ∈ T ↔ ∃ p ∈ F, p.1 = v.val := by simp [T]
    have nd : (F.map Prod.fst).Nodup := hf.1.map_on fun p hp q hq eq =>
      Prod.ext eq ((stars p hp q hq).2 eq)
    have hcard : F.length ≤ T.card := by
      have hs : (F.map Prod.fst).toFinset ⊆ T.image Fin.val := by
        intro a ha
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
        let v : Fin n := ⟨p.1, (hf.2 p hp).1⟩
        exact Finset.mem_image.mpr ⟨v, (mem v).mpr ⟨p, hp, rfl⟩, rfl⟩
      simpa [List.toFinset_card_of_nodup nd, Finset.card_image_of_injective _ Fin.val_injective]
        using Finset.card_le_card hs
    refine ⟨Tᶜ, ?_, fun v => or_iff_not_imp_left.mpr fun hv => ?_⟩
    · rw [Finset.card_compl, Fintype.card_fin]
      change n - T.card ≤ k
      omega
    · obtain ⟨p, hp, heq⟩ := (mem v).mp (by simpa using hv)
      let u : Fin n := ⟨p.2, (hf.2 p hp).2.1⟩
      refine ⟨u, Finset.mem_compl.mpr fun hu => ?_, SimpleGraph.Adj.symm ?_⟩
      · obtain ⟨q, hq, eq⟩ := (mem u).mp hu
        exact (stars p hp q hq).1 eq.symm
      · refine ⟨fun eq => (hf.2 p hp).2.2.1 (heq.trans (congrArg Fin.val eq)), ?_⟩
        change (v.val, p.2) ∈ E ∨ (p.2, v.val) ∈ E
        rw [← heq]
        exact sub _ hp

private theorem compress {n k : ℕ} {E : Edges} (h : WellFormed (n, E, k))
    (hd : DominatingSetFeasible (n, E, k)) :
    ∃ C F, StructureOK E C F ∧ DominatingSet.WellFormed (n, F, k) ∧ n ≤ k + F.length ∧
      C.length ≤ 2 * E.length ∧ (∀ v ∈ C, v < n) ∧ F.length ≤ 2 * E.length := by
  classical
  obtain ⟨he, ⟨D, clique, indep⟩, -, -⟩ := h
  obtain ⟨S, budget, dom⟩ := hd
  let ends := E.map Prod.fst ++ E.map Prod.snd
  let C := ends.filter fun a => decide (a ∈ D.image Fin.val)
  have ofC {a : ℕ} (ha : a ∈ C) : ∃ v ∈ D, v.val = a :=
    Finset.mem_image.mp (of_decide_eq_true (List.mem_filter.mp ha).2)
  have pick (v : Fin n) : ∃ u : Fin n, v ∈ Sᶜ → u ∈ S ∧ (Graph (n, E, k)).Adj u v := by
    by_cases hv : v ∈ S
    · exact ⟨v, fun h => False.elim (Finset.mem_compl.mp h hv)⟩
    · obtain ⟨u, hu⟩ := (dom v).resolve_left hv
      exact ⟨u, fun _ => hu⟩
  choose f hf using pick
  let F := Sᶜ.toList.map fun v => (v.val, (f v).val)
  have arc {p} (hp : p ∈ F) : ∃ v ∈ Sᶜ, (v.val, (f v).val) = p := by
    simpa only [F, List.mem_map, Finset.mem_toList] using hp
  have separate {p q} (hp : p ∈ F) (hq : q ∈ F) : p.2 ≠ q.1 ∧ (p.1 = q.1 → p.2 = q.2) := by
    obtain ⟨v, hv, rfl⟩ := arc hp
    obtain ⟨w, hw, rfl⟩ := arc hq
    exact ⟨fun eq => Finset.mem_compl.mp hw (Fin.ext eq ▸ (hf v hv).1),
      fun eq => congrArg (fun u => (f u).val) (Fin.ext eq)⟩
  have included (p) (hp : p ∈ F) : p ∈ E ∨ p.swap ∈ E := by
    obtain ⟨v, hv, rfl⟩ := arc hp
    exact (hf v hv).2.symm.2
  have nd : (F.map Prod.fst).Nodup := by
    rw [show F.map Prod.fst = Sᶜ.toList.map Fin.val by simp [F, Function.comp_def]]
    exact List.Nodup.map Fin.val_injective (Finset.nodup_toList _)
  refine ⟨C, F, ⟨?_, ?_, included, fun _ hp _ hq => separate hp hq⟩,
    ⟨List.Nodup.of_map _ nd, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro e hem
    obtain ⟨ha, hb, ne, -⟩ := he.2 e hem
    let a : Fin n := ⟨e.1, ha⟩
    let b : Fin n := ⟨e.2, hb⟩
    have inside : a ∈ D ∨ b ∈ D := by
      by_contra! hout
      have hn : a ≠ b := fun eq => ne (congrArg Fin.val eq)
      exact indep (Finset.mem_compl.mpr hout.1) (Finset.mem_compl.mpr hout.2) hn ⟨hn, .inl hem⟩
    exact inside.imp (fun h => List.mem_filter.mpr ⟨List.mem_append_left _
      (List.mem_map.mpr ⟨e, hem, rfl⟩), decide_eq_true (Finset.mem_image_of_mem _ h)⟩)
      (fun h => List.mem_filter.mpr ⟨List.mem_append_right _
        (List.mem_map.mpr ⟨e, hem, rfl⟩), decide_eq_true (Finset.mem_image_of_mem _ h)⟩)
  · intro a ha b hb
    obtain ⟨v, hv, rfl⟩ := ofC ha
    obtain ⟨w, hw, rfl⟩ := ofC hb
    exact or_iff_not_imp_left.mpr fun ne => (clique hv hw (fun eq => ne (congrArg Fin.val eq))).2
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := arc hp
    exact ⟨v.isLt, (f v).isLt, (separate hp hp).1.symm, fun h => (separate hp h).1 rfl⟩
  · simp only [F, List.length_map, Finset.length_toList, Finset.card_compl, Fintype.card_fin]
    change S.card ≤ k at budget
    omega
  · exact (List.length_filter_le _ ends).trans (by simp [ends, two_mul])
  · intro a ha
    obtain ⟨v, -, rfl⟩ := ofC ha
    exact v.isLt
  · have sub : F.map Prod.fst ⊆ ends := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      rcases included p hp with h | h
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨p, h, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨p.swap, h, rfl⟩)
    simpa [ends, two_mul] using (nd.subperm sub).length_le

/-! ### Verification on decoded lists -/

local instance decWellFormed (i : DominatingSetInstance) :
    Decidable (DominatingSet.WellFormed i) := by
  delta DominatingSet.WellFormed
  infer_instance

local instance decStructureOK (E : Edges) (C : List ℕ) (F : Edges) :
    Decidable (StructureOK E C F) := by
  unfold StructureOK
  infer_instance

private def check (i : DominatingSetInstance) (w : Certificate) : Bool :=
  decide (DominatingSet.WellFormed i ∧ DominatingSet.WellFormed (i.1, w.2, i.2.2) ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧ i.1 ≤ i.2.2 + w.2.length ∧ StructureOK i.2.1 w.1 w.2)

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw (fun z : DominatingSetInstance × Certificate =>
    check z.1 z.2) := by
  simp only [check, Bool.decide_and]
  delta DominatingSet.WellFormed StructureOK
  simp only [Prod.swap, ← List.dedup_eq_self, ne_eq, Bool.decide_and, List.decide_forall_mem,
    Bool.decide_or, decide_not]
  simp only [Decidable.imp_iff_not_or, Bool.decide_or, decide_not]
  fun_prop

private theorem short {n k : ℕ} {E F : Edges} {C : List ℕ}
    (hf : DominatingSet.WellFormed (n, F, k)) (hc : C.length ≤ 2 * E.length)
    (hv : ∀ a ∈ C, a < n) (hl : F.length ≤ 2 * E.length) :
    (bitEncode (C, F)).length ≤ 5 * (bitEncode (n, E, k)).length ^ 2 + 1 := by
  let s := (bitEncode (n, E, k)).length
  have ⟨he, hn⟩ : 2 * E.length ≤ s ∧ 2 * (bitEncode n).length + 1 ≤ s := by
    simp only [s, PolyRaw.length_encode_prod]
    have := PolyRaw.length_le_encode_list E
    omega
  have c := PolyRaw.length_encode_list_le C (bitEncode n).length fun a ha =>
    PolyRaw.length_encode_nat_mono (hv a ha).le
  have f := PolyRaw.length_encode_list_le F (3 * (bitEncode n).length + 1) fun p hp => by
    rw [PolyRaw.length_encode_prod]
    have := PolyRaw.length_encode_nat_mono (b := n) (hf.2 p hp).1.le
    have := PolyRaw.length_encode_nat_mono (b := n) (hf.2 p hp).2.1.le
    omega
  rw [PolyRaw.length_encode_prod]
  have c' := c.trans (Nat.mul_le_mul (hc.trans he) hn)
  have f' := f.trans (Nat.mul_le_mul (hl.trans he)
    (show 2 * (3 * (bitEncode n).length + 1) + 1 ≤ 3 * s by omega))
  nlinarith only [c', f']

/-- **DOMINATING SET for split graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem dominatingSetSplitGraphs_mem_NP :
    dominatingSetSplitGraphsDec ∈ Cslib.Complexity.NP := by
  have ec := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have ed := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod ec polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod ed polyDecodable_nat))
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat) ec)
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) ed)
    (P := fun i => WellFormed i ∧ DominatingSetFeasible i) ?_ polyCheck ?_
    (Polynomial.C 5 * Polynomial.X ^ 2 + 1) ?_
  · intro x
    cases hx : bitDecode (α := DominatingSetInstance) x <;> simp [dominatingSetSplitGraphsDec, hx]
  · rintro ⟨n, E, k⟩ ⟨C, F⟩ hw
    obtain ⟨he, hf, pos, le, budget, good⟩ := of_decide_eq_true hw
    obtain ⟨split, dom⟩ := recover hf budget good
    exact ⟨⟨he, split, pos, le⟩, dom⟩
  · rintro ⟨n, E, k⟩ ⟨h, hd⟩
    obtain ⟨C, F, good, hf, budget, hc, hv, hl⟩ := compress h hd
    refine ⟨(C, F), ?_, by simpa using short hf hc hv hl⟩
    exact decide_eq_true ⟨h.1, hf, h.2.2.1, h.2.2.2, budget, good⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs
