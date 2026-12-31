/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BipartiteContractionDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# BIPARTITE CONTRACTION belongs to NP

The binary vertex count can be exponentially larger than the input, so a certificate need not
mention every vertex. It is a pair of lists: the vertices of the second of two colors, and pairs
`(v, r)` of a vertex and its root. A vertex that starts no pair is its own root. The verifier tests
that the edge list is well formed, that the number of pairs is at most the budget `K`, and that the
two ends of every edge have the same root or different colors.

An accepted certificate gives a contraction. Its classes are the connected components of the graph
formed by the edges whose ends have the same color. The root is constant on a class, so distinct
vertices that start no pair lie in distinct classes, and `n` vertices have at least `n - K`
classes. An edge between two classes has ends of different colors, so the quotient is bipartite.
Conversely, for a well-formed instance, the choice of a root in each class of a contraction within
the budget gives an accepted certificate, with colors and pairs listed only for ends of edges.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteContraction

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

-- The vertices of the second color, and pairs of a vertex and its root.
private abbrev Cert := List ℕ × List (ℕ × ℕ)

-- The root of `v`: the partner in the first pair that starts with `v`, or `v` without such a pair.
private def root (F : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  ((F.filter fun p => decide (p.1 = v)).map Prod.snd ++ [v]).headD 0

-- The edge list is well formed, there are at most `K` pairs, and the ends of every edge have the
-- same root or different colors.
private def check (z : BipartiteContractionInstance × Cert) : Bool :=
  decide (z.1.2.1.dedup = z.1.2.1) && !decide (z.1.2.2 < z.2.2.length) &&
    z.1.2.1.all fun e => decide (e.1 < z.1.1) && decide (e.2 < z.1.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ z.1.2.1) && (decide (root z.2.2 e.1 = root z.2.2 e.2) ||
        !decide (decide (e.1 ∈ z.2.1) = decide (e.2 ∈ z.2.1)))

private theorem polyRaw_check : PolyRaw check := by
  unfold check root
  fun_prop

-- `check` in propositional form.
private theorem check_iff {i : BipartiteContractionInstance} {c : Cert} :
    check (i, c) = true ↔ WellFormed i ∧ c.2.length ≤ i.2.2 ∧
      ∀ e ∈ i.2.1, (e.1 ∈ c.1 ↔ e.2 ∈ c.1) → root c.2 e.1 = root c.2 e.2 := by
  simp only [check, WellFormed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, List.dedup_eq_self, not_lt,
    decide_eq_decide, or_comm, ← imp_iff_not_or, and_assoc, forall_and]
  tauto

-- Either `F` contains the pair of `v` and its root, or `v` is its own root and starts no pair.
private theorem root_spec (F : List (ℕ × ℕ)) (v : ℕ) :
    (v, root F v) ∈ F ∨ root F v = v ∧ v ∉ F.map Prod.fst := by
  unfold root
  cases h : F.filter fun p => decide (p.1 = v) with
  | nil => exact Or.inr ⟨rfl, fun hv => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      exact List.filter_eq_nil_iff.mp h p hp (decide_eq_true rfl)⟩
  | cons p l =>
    obtain ⟨hp, hv⟩ := List.mem_filter.mp (h ▸ List.mem_cons_self : p ∈ F.filter _)
    exact Or.inl (of_decide_eq_true hv ▸ hp)

/-! ### From a certificate to a contraction -/

-- If `check` accepts some certificate, then the instance is well formed and feasible.
private theorem sound {i : BipartiteContractionInstance} {c : Cert} (h : check (i, c) = true) :
    WellFormed i ∧ BipartiteContractionFeasible i := by
  classical
  obtain ⟨hw, hK, hE⟩ := check_iff.mp h
  refine ⟨hw, ?_⟩
  -- The edges whose ends have the same color. The classes are the components of this graph.
  let H : SimpleGraph (Fin i.1) :=
    { Adj u v := (Graph i).Adj u v ∧ (u.val ∈ c.1 ↔ v.val ∈ c.1)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hconst {β : Type} (g : Fin i.1 → β) (hg : ∀ u v, H.Adj u v → g u = g v) {u v : Fin i.1}
      (h : H.connectedComponentMk u = H.connectedComponentMk v) : g u = g v := by
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact h
    induction p with
    | nil => rfl
    | cons ha p ih => exact (hg _ _ ha).trans (ih (SimpleGraph.ConnectedComponent.sound ⟨p⟩))
  have hroot (u v : Fin i.1) (h : H.Adj u v) : root c.2 u = root c.2 v := by
    rcases h.1.2 with he | he
    · exact hE _ he h.2
    · exact (hE _ he h.2.symm).symm
  let _ := Fintype.ofFinite H.ConnectedComponent
  let e := Fintype.equivFin H.ConnectedComponent
  refine ⟨_, fun v => e (H.connectedComponentMk v), fun x => ?_, ?_, ?_⟩
  · have hx : {v | e (H.connectedComponentMk v) = x} = (e.symm x).supp := by
      ext v
      exact e.eq_symm_apply.symm
    rw [hx]
    exact (e.symm x).connected_toSimpleGraph.mono fun _ _ (h : H.Adj _ _) => h.1
  · -- Every vertex starts a pair or is the root of its component.
    have hsub : Finset.range i.1 ⊆
        (Finset.univ.image fun C : H.ConnectedComponent => root c.2 C.out) ∪
          (c.2.map Prod.fst).toFinset := by
      intro v hv
      rw [Finset.mem_union, List.mem_toFinset]
      rcases root_spec c.2 v with h | ⟨h, -⟩
      · exact Or.inr (List.mem_map_of_mem h)
      · refine Or.inl (Finset.mem_image.mpr ⟨H.connectedComponentMk ⟨v, Finset.mem_range.mp hv⟩,
          Finset.mem_univ _, ?_⟩)
        exact (hconst (fun u => root c.2 u) hroot (Quot.out_eq _)).trans h
    have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le (List.toFinset_card_le _)))
    rw [Finset.card_range, List.length_map] at hcard
    exact hcard.trans (Nat.add_le_add_left hK _)
  · refine (SimpleGraph.Coloring.mk (fun x => decide ((e.symm x).out.val ∈ c.1))
      fun {x y} hxy hc => ?_).colorable
    obtain ⟨hne, u, v, ha, rfl, rfl⟩ := (SimpleGraph.map_adj' _ _ _ _).mp hxy
    have hcol (w : Fin i.1) : decide ((e.symm (e (H.connectedComponentMk w))).out.val ∈ c.1) =
        decide (w.val ∈ c.1) := by
      rw [e.symm_apply_apply]
      exact hconst (fun w => decide (w.val ∈ c.1)) (fun _ _ h => decide_eq_decide.mpr h.2)
        (Quot.out_eq _)
    rw [hcol, hcol, decide_eq_decide] at hc
    exact hne (congrArg e (SimpleGraph.ConnectedComponent.sound
      (show H.Adj u v from ⟨ha, hc⟩).reachable))

/-! ### Building a sparse certificate -/

-- A well-formed feasible instance with encoding of length `L` has an accepted certificate with
-- encoding of length at most `20 (L + 1) ^ 2`.
private theorem complete {i : BipartiteContractionInstance} (hw : WellFormed i)
    (hf : BipartiteContractionFeasible i) :
    ∃ c, check (i, c) = true ∧ (bitEncode c).length ≤ 20 * ((bitEncode i).length + 1) ^ 2 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨m, f, hconn, hK, ⟨col⟩⟩ := hf
  let r (x : Fin m) : {v | f v = x} := Classical.choice (hconn x).nonempty
  -- Colors and roots of the vertices, extended to all numbers.
  let g : ℕ → Bool := Function.extend Fin.val (fun v => decide (col (f v) = 1)) fun _ => false
  let ρ : ℕ → ℕ := Function.extend Fin.val (fun v => (r (f v)).val.val) id
  have hg (v : Fin n) : g v = decide (col (f v) = 1) := Fin.val_injective.extend_apply _ _ v
  have hρ (v : Fin n) : ρ v = (r (f v)).val.val := Fin.val_injective.extend_apply _ _ v
  -- Only ends of edges are listed, even if there are exponentially many isolated vertices.
  let ends := E.flatMap fun e => [e.1, e.2]
  have hends {v : ℕ} : v ∈ ends ↔ ∃ e ∈ E, v = e.1 ∨ v = e.2 := by simp [ends]
  have hlt {v : ℕ} (hv : v ∈ ends) : v < n := by
    obtain ⟨e, he, rfl | rfl⟩ := hends.mp hv
    · exact (hw.2 e he).1
    · exact (hw.2 e he).2.1
  let D := ends.dedup.filter fun v => !decide (ρ v = v)
  have hD {v : ℕ} : v ∈ D ↔ v ∈ ends ∧ ρ v ≠ v := by simp [D]
  have hDn : D.Nodup := (List.nodup_dedup _).filter _
  let F := D.map fun v => (v, ρ v)
  have hroot {v : ℕ} (hv : v ∈ ends) : root F v = ρ v := by
    rcases root_spec F v with h | ⟨h, hn⟩
    · obtain ⟨w, -, he⟩ := List.mem_map.mp h
      obtain ⟨rfl, he⟩ := Prod.ext_iff.mp he
      exact he.symm
    · by_contra hne
      exact hn (List.mem_map_of_mem (List.mem_map_of_mem
        (hD.mpr ⟨hv, fun he => hne (h.trans he.symm)⟩)))
  refine ⟨(ends.filter g, F), check_iff.mpr ⟨hw, ?_, fun e he hc => ?_⟩, ?_⟩
  · -- The roots of the classes are `m` distinct numbers below `n` outside `D`.
    have hinj : Function.Injective fun x => (r x).val.val := fun x y h =>
      (r x).property.symm.trans ((congrArg f (Fin.ext h)).trans (r y).property)
    have hr (x : Fin m) : ρ (r x).val.val = (r x).val.val :=
      (hρ _).trans (congrArg (fun y => (r y).val.val) (r x).property)
    let R := Finset.univ.image fun x => (r x).val.val
    have hR : R ⊆ Finset.range n := fun v hv => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mpr (r x).val.isLt
    have hsub : D.toFinset ⊆ Finset.range n \ R := fun v hv => by
      obtain ⟨hv, hne⟩ := hD.mp (List.mem_toFinset.mp hv)
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hlt hv), fun h => ?_⟩
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp h
      exact hne (hr x)
    have h₁ := Finset.card_le_card hsub
    have h₂ := Finset.card_sdiff_add_card_eq_card hR
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      Finset.card_range] at h₂
    rw [List.toFinset_card_of_nodup hDn] at h₁
    change n ≤ m + K at hK
    change (D.map _).length ≤ K
    rw [List.length_map]
    omega
  · -- The ends of an edge that have the same color lie in the same class.
    have h₁ : e.1 ∈ ends := hends.mpr ⟨e, he, Or.inl rfl⟩
    have h₂ : e.2 ∈ ends := hends.mpr ⟨e, he, Or.inr rfl⟩
    let u : Fin n := ⟨e.1, hlt h₁⟩
    let v : Fin n := ⟨e.2, hlt h₂⟩
    have ha : (Graph (n, E, K)).Adj u v :=
      ⟨fun h => (hw.2 e he).2.2.1 (congrArg Fin.val h), Or.inl he⟩
    have hf : f u = f v := by
      by_contra h
      have := col.valid (SimpleGraph.map_adj_apply' ha h)
      simp only [List.mem_filter, h₁, h₂, true_and] at hc
      rw [show e.1 = u.val from rfl, show e.2 = v.val from rfl, hg, hg] at hc
      simp only [decide_eq_true_eq] at hc
      omega
    rw [hroot h₁, hroot h₂]
    exact (hρ u).trans ((congrArg (fun x => (r x).val.val) hf).trans (hρ v).symm)
  · set L := (bitEncode (n, E, K)).length with hL
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hL
    have hE := length_le_length_bitEncode E
    have hs {v : ℕ} (hv : v < n) : v.size ≤ L := (Nat.size_le_size hv.le).trans (by omega)
    have hl : ends.length ≤ 2 * L := by
      simp only [ends, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
        List.sum_replicate, smul_eq_mul]
      omega
    have h₁ : (bitEncode (ends.filter g)).length ≤ 2 * L * (2 * L + 1) :=
      (length_bitEncode_list_le fun v hv => (BinaryNatEncoding.length_bitEncode v).trans_le
        (hs (hlt (List.mem_of_mem_filter hv)))).trans
        (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans hl))
    have h₂ : (bitEncode F).length ≤ 2 * L * (2 * (3 * L + 1) + 1) := by
      refine (length_bitEncode_list_le fun p hp => ?_).trans (Nat.mul_le_mul_right _
        ((List.length_map _).trans_le (((List.length_filter_le _ _).trans
          (List.dedup_sublist _).length_le).trans hl)))
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
      have hv := hlt (hD.mp hv).1
      have h₁ := hs hv
      have h₂ := hs (show ρ v < n from (hρ ⟨v, hv⟩).trans_lt (r _).val.isLt)
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      dsimp only
      omega
    rw [length_bitEncode_prod]
    linarith

/-- **BIPARTITE CONTRACTION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem bipartiteContraction_mem_NP :
    bipartiteContractionDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dn := polyDecodable_nat
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod cp cn))
    (polyDecodable_prod dn (polyDecodable_prod dp dn))
    (polyCanonical_prod (polyCanonical_list cn) cp) (polyDecodable_prod (polyDecodable_list dn) dp)
    (P := fun i => WellFormed i ∧ BipartiteContractionFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => sound) (Polynomial.C 20 * (Polynomial.X + 1) ^ 2) fun i hi => ?_
  · cases hx : bitDecode (α := BipartiteContractionInstance) x <;>
      simp [bipartiteContractionDec, hx]
  · simpa using complete hi.1 hi.2

end MetaMathlibExt.Complexity.NPComplete.BipartiteContraction
