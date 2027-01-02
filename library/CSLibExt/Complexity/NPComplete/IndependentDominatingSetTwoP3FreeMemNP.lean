/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3FreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# INDEPENDENT DOMINATING SET for 2P₃-free graphs belongs to NP

The binary vertex count can be exponentially larger than the input. Instead of listing the
independent dominating set, the certificate lists its complement: each omitted vertex has a
neighbour in the set, so there are at most twice as many omissions as edges. The set is
independent exactly when every edge meets the list. Likewise, all six vertices of an induced `2P₃`
occur as edge endpoints, so the verifier finds one by a fixed number of nested searches of the
edge list. A yes-instance with canonical encoding of length `m` has an accepted certificate of
encoded length at most `m ^ 2`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3Free

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod)
open IndependentDominatingSet
  (IndependentDominatingSetInstance Graph IndependentDominatingSetFeasible)

private abbrev Edges := List (ℕ × ℕ)

-- Each edge in both directions.
private def arcs (E : Edges) : Edges := E ++ E.map fun e => (e.2, e.1)

private theorem adj_iff {n k : ℕ} {E : Edges} (h : IndependentDominatingSet.WellFormed (n, E, k))
    {u v : Fin n} : (Graph (n, E, k)).Adj u v ↔ (u.val, v.val) ∈ arcs E := by
  have h₁ := h.2 (u, v)
  have h₂ := h.2 (v, u)
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, arcs] at *
  grind

private theorem arcs_lt {n k : ℕ} {E : Edges} (h : IndependentDominatingSet.WellFormed (n, E, k))
    {e : ℕ × ℕ} (he : e ∈ arcs E) : e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  have := h.2
  simp only [arcs] at *
  grind

/-! ### Induced copies: a fixed number of arc choices -/

-- If `A` lists each edge of a graph in both directions, then these are the induced paths on three
-- vertices, each as the list of its vertices in order.
private def paths (A : Edges) : List (List ℕ) :=
  A.flatMap fun p =>
    (A.filter fun q => p.2 = q.1 && !decide (p.1 = q.2) && !decide ((p.1, q.2) ∈ A)).map fun q =>
      [p.1, p.2, q.2]

private theorem mem_paths {A : Edges} {s : List ℕ} : s ∈ paths A ↔
    ∃ a b c, (a, b) ∈ A ∧ (b, c) ∈ A ∧ a ≠ c ∧ (a, c) ∉ A ∧ [a, b, c] = s := by
  simp only [paths, List.mem_flatMap, List.mem_map, List.mem_filter]
  grind

-- Two of these paths with no edge between them. They form an induced `2P₃`.
private def HasCopy (A : Edges) : Prop :=
  ∃ s ∈ paths A, ∃ t ∈ paths A, ∀ u ∈ s, ∀ v ∈ t, (u, v) ∉ A

private theorem hasCopy_iff {n k : ℕ} {E : Edges}
    (h : IndependentDominatingSet.WellFormed (n, E, k)) :
    HasCopy (arcs E) ↔ (SimpleGraph.pathGraph 3 ⊕g SimpleGraph.pathGraph 3).IsIndContained
      (Graph (n, E, k)) := by
  constructor
  · rintro ⟨_, hs, _, ht, hE⟩
    obtain ⟨a, b, c, hp, hq, hac, hn, rfl⟩ := mem_paths.mp hs
    obtain ⟨d, e, f, hr, hs, hdf, hm, rfl⟩ := mem_paths.mp ht
    let g : Fin 3 ⊕ Fin 3 → Fin n := Sum.elim
      ![⟨a, (arcs_lt h hp).1⟩, ⟨b, (arcs_lt h hp).2.1⟩, ⟨c, (arcs_lt h hq).2.1⟩]
      ![⟨d, (arcs_lt h hr).1⟩, ⟨e, (arcs_lt h hr).2.1⟩, ⟨f, (arcs_lt h hs).2.1⟩]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hE
    have irr v : (v, v) ∉ arcs E := fun hv => (arcs_lt h hv).2.2 rfl
    have symm {u v} : (u, v) ∈ arcs E → (v, u) ∈ arcs E := by simp [arcs, or_comm]
    have hg i j : (g i = g j → i = j) ∧ ((Graph (n, E, k)).Adj (g i) (g j) ↔
        (SimpleGraph.pathGraph 3 ⊕g SimpleGraph.pathGraph 3).Adj i j) := by
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [g, SimpleGraph.pathGraph_adj, adj_iff h] <;> grind
    exact ⟨⟨⟨g, fun i j => (hg i j).1⟩, fun {i j} => (hg i j).2⟩⟩
  · rintro ⟨g⟩
    have hg i j := (adj_iff h).symm.trans (g.map_adj_iff (v := i) (w := j))
    refine ⟨[g (.inl 0), g (.inl 1), g (.inl 2)], mem_paths.mpr ⟨_, _, _, ?_, ?_, ?_, ?_, rfl⟩,
      [g (.inr 0), g (.inr 1), g (.inr 2)], mem_paths.mpr ⟨_, _, _, ?_, ?_, ?_, ?_, rfl⟩, ?_⟩ <;>
        simp [hg, SimpleGraph.pathGraph_adj, Fin.val_inj]

/-! ### The certificate -/

-- The certificate `L` lists the vertices outside the independent dominating set.
private def check (i : IndependentDominatingSetInstance) (L : List ℕ) : Prop :=
  IndependentDominatingSet.WellFormed i ∧ ¬ HasCopy (arcs i.2.1) ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧
    L.Nodup ∧ (∀ v ∈ L, v < i.1) ∧ i.1 ≤ L.length + i.2.2 ∧
    (∀ e ∈ arcs i.2.1, e.1 ∈ L ∨ e.2 ∈ L) ∧ ∀ v ∈ L, ∃ e ∈ arcs i.2.1, e.1 ∉ L ∧ e.2 = v

private instance (i : IndependentDominatingSetInstance) (L : List ℕ) : Decidable (check i L) := by
  unfold check IndependentDominatingSet.WellFormed HasCopy
  infer_instance

private theorem sound {i : IndependentDominatingSetInstance} {L : List ℕ} (h : check i L) :
    WellFormed i ∧ IndependentDominatingSetFeasible i := by
  obtain ⟨n, E, k⟩ := i
  obtain ⟨hw, hp, hk, hkn, hd, hb, hL, hit, dom⟩ := h
  have hb' : ∀ v ∈ L.toFinset, v < n := by simpa using hb
  have mem (v : Fin n) : v ∈ (L.toFinset.attachFin hb')ᶜ ↔ v.val ∉ L := by simp
  refine ⟨⟨hw, mt (hasCopy_iff hw).mpr hp, hk, hkn⟩, (L.toFinset.attachFin hb')ᶜ, ?_, fun v => ?_,
    fun u hu v hv _ huv => (hit _ ((adj_iff hw).mp huv)).elim ((mem u).mp hu) ((mem v).mp hv)⟩
  · rw [Finset.card_compl, Fintype.card_fin, Finset.card_attachFin, List.toFinset_card_of_nodup hd]
    exact Nat.sub_le_iff_le_add'.mpr hL
  · rw [mem, or_iff_not_imp_left, not_not]
    intro hv
    obtain ⟨⟨u, _⟩, he, hu, rfl⟩ := dom _ hv
    exact ⟨⟨u, (arcs_lt hw he).1⟩, (mem _).mpr hu, (adj_iff hw).mpr he⟩

private theorem complete {i : IndependentDominatingSetInstance} (hw : WellFormed i)
    (hf : IndependentDominatingSetFeasible i) :
    ∃ L, check i L ∧ (bitEncode L).length ≤ (bitEncode i).length ^ 2 := by
  obtain ⟨n, E, k⟩ := i
  obtain ⟨hw, hp, hk, hkn⟩ := hw
  obtain ⟨S, hs, dom, ind⟩ := hf
  change Finset (Fin n) at S
  let L := Sᶜ.toList.map Fin.val
  have mem (v : Fin n) : v.val ∈ L ↔ v ∉ S := by simp [L, Fin.val_inj]
  have hd : L.Nodup := (Finset.nodup_toList _).map Fin.val_injective
  have hb : ∀ v ∈ L, v < n := by simp +contextual [L]
  have hdom : ∀ v ∈ L, ∃ e ∈ arcs E, e.1 ∉ L ∧ e.2 = v := by
    intro v hv
    obtain ⟨u, hu, h⟩ := (dom ⟨v, hb v hv⟩).resolve_left ((mem ⟨v, hb v hv⟩).mp hv)
    exact ⟨_, (adj_iff hw).mp h, by simpa [mem] using hu, rfl⟩
  refine ⟨L, ⟨hw, mt (hasCopy_iff hw).mp hp, hk, hkn, hd, hb, ?_, fun e he => ?_, hdom⟩, ?_⟩
  · simp only [L, List.length_map, Finset.length_toList, Finset.card_compl, Fintype.card_fin]
    dsimp only at hs ⊢
    omega
  · obtain ⟨h₁, h₂, -⟩ := arcs_lt hw he
    have h := (adj_iff hw (u := ⟨e.1, h₁⟩) (v := ⟨e.2, h₂⟩)).mpr he
    rw [mem ⟨e.1, h₁⟩, mem ⟨e.2, h₂⟩, ← not_and_or]
    exact fun hS => ind _ hS.1 _ hS.2 h.ne h
  · -- This list is at most twice as long as the edge list, whatever the binary vertex count.
    have hsub : L ⊆ (arcs E).map Prod.snd := fun v hv => by
      obtain ⟨e, he, -, h⟩ := hdom v hv
      exact List.mem_map.mpr ⟨e, he, h⟩
    have hl : L.length ≤ 2 * E.length := by
      simpa [arcs, two_mul] using (List.subperm_of_subset hd hsub).length_le
    have hE := PolyRaw.length_le_encode_list E
    refine (list_nat_encode_length_le L n.size fun v hv => Nat.size_le_size (hb v hv).le).trans ?_
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, sq]
    exact Nat.mul_le_mul (by omega) (by omega)

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun q : IndependentDominatingSetInstance × List ℕ =>
    decide (check q.1 q.2) := by
  simp only [check, IndependentDominatingSet.WellFormed, HasCopy, paths, arcs,
    ← List.dedup_eq_self, ne_eq, Bool.decide_and, Bool.decide_or, decide_not,
    List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-- **INDEPENDENT DOMINATING SET for 2P₃-free graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem independentDominatingSetTwoP3Free_mem_NP :
    independentDominatingSetTwoP3FreeDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := IndependentDominatingSetInstance)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ IndependentDominatingSetFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.X ^ 2) fun i h => ?_
  · cases h : bitDecode (α := IndependentDominatingSetInstance) x <;>
      simp [independentDominatingSetTwoP3FreeDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3Free
