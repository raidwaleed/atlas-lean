/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LineGraphHamiltonianCircuitDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Order.Sym2

/-!
# HAMILTONIAN CIRCUIT on line graphs belongs to NP

This module proves `lineGraphHamiltonianCircuit_mem_NP`: HAMILTONIAN CIRCUIT restricted to line
graphs belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianCircuit

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph
  HamiltonianCycleUndirectedFeasible)

private abbrev Inst := HamiltonianCycleUndirectedInstance

/-! ### Labels exhibiting a line graph -/

-- A vertex is labelled `(a, b)` with `a < b`: the endpoints of the edge of a root graph that it
-- stands for. Two vertices are adjacent exactly when their labels share an entry.

-- The labels `l` and `m` share an entry.
private abbrev Meet (l m : ℕ × ℕ) : Prop := l.1 = m.1 ∨ l.1 = m.2 ∨ l.2 = m.1 ∨ l.2 = m.2

-- The labels `L` of the vertices exhibit the graph of `i` as a line graph.
private def Rooted (i : Inst) (L : List (ℕ × ℕ)) : Prop :=
  L.length = i.1 ∧ (∀ l ∈ L, l.1 < l.2) ∧ L.Nodup ∧
    (∀ e ∈ i.2, Meet (L.getD e.1 (0, 0)) (L.getD e.2 (0, 0))) ∧
    ∀ l ∈ L, ∀ m ∈ L, l ≠ m → Meet l m →
      ∃ e ∈ i.2, (L.getD e.1 (0, 0) = l ∧ L.getD e.2 (0, 0) = m) ∨
        (L.getD e.1 (0, 0) = m ∧ L.getD e.2 (0, 0) = l)

private theorem isLineGraph_of_rooted {i : Inst} {L : List (ℕ × ℕ)}
    (hw : HamiltonianCycleUndirected.WellFormed i) (h : Rooted i L) :
    MetaMathlibExt.SimpleGraph.IsLineGraph (Graph i) := by
  obtain ⟨n, es⟩ := i
  obtain ⟨hlen, hord, hnd, hedge, hlink⟩ := h
  change L.length = n at hlen
  -- The label of a vertex.
  let lab : Fin n → ℕ × ℕ := fun v => L[v.1]'(by rw [hlen]; exact v.2)
  have hget (v : ℕ) (hv : v < n) : L.getD v (0, 0) = lab ⟨v, hv⟩ := List.getD_eq_getElem _ _ _
  have hmem (v : Fin n) : lab v ∈ L := List.getElem_mem _
  have hinj : Function.Injective lab := fun u v huv => Fin.ext ((hnd.getElem_inj_iff).mp huv)
  have hadj (u v : Fin n) : (Graph (n, es)).Adj u v ↔ u ≠ v ∧ Meet (lab u) (lab v) := by
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨huv, he | he⟩
      · exact ⟨huv, by simpa only [hget _ u.2, hget _ v.2] using hedge _ he⟩
      · have hm := hedge _ he
        simp only [hget _ u.2, hget _ v.2] at hm
        refine ⟨huv, ?_⟩
        rcases hm with h | h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr (Or.inl h.symm))
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr (Or.inr h.symm))
    · rintro ⟨huv, hm⟩
      obtain ⟨e, he, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hlink _ (hmem u) _ (hmem v) (hinj.ne huv) hm <;>
        obtain ⟨b₁, b₂, -, -⟩ := hw.2.2 e he <;>
        rw [hget _ b₁] at h₁ <;> rw [hget _ b₂] at h₂ <;>
        refine ⟨huv, ?_⟩
      · left
        rw [← congrArg Fin.val (hinj h₁), ← congrArg Fin.val (hinj h₂)]
        exact he
      · right
        rw [← congrArg Fin.val (hinj h₁), ← congrArg Fin.val (hinj h₂)]
        exact he
  -- The root graph has the labels as its edges.
  set k := (L.map Prod.snd).sum + 1 with hk
  have hlt (l : ℕ × ℕ) (hl : l ∈ L) : l.1 < k ∧ l.2 < k := by
    have : l.2 ≤ (L.map Prod.snd).sum := List.le_sum_of_mem (List.mem_map_of_mem hl)
    have := hord l hl
    omega
  let H : SimpleGraph (Fin k) := SimpleGraph.fromRel fun a b => ((a : ℕ), (b : ℕ)) ∈ L
  let φ : Fin n → H.edgeSet := fun v =>
    ⟨s(⟨(lab v).1, (hlt _ (hmem v)).1⟩, ⟨(lab v).2, (hlt _ (hmem v)).2⟩), by
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj]
      exact ⟨fun e => (hord _ (hmem v)).ne (congrArg Fin.val e), Or.inl (hmem v)⟩⟩
  have hφ : Function.Injective φ := by
    intro u v huv
    have h := congrArg Subtype.val huv
    simp only [φ, Sym2.eq_iff, Fin.mk.injEq] at h
    apply hinj
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext h₁ h₂
    · have := hord _ (hmem u)
      have := hord _ (hmem v)
      omega
  have hsurj : Function.Surjective φ := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | mk a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at he
      obtain ⟨-, hab | hba⟩ := he
      · obtain ⟨j, hj, hjl⟩ := List.getElem_of_mem hab
        exact ⟨⟨j, hlen ▸ hj⟩, Subtype.ext (Sym2.eq_iff.mpr
          (Or.inl ⟨Fin.ext (congrArg Prod.fst hjl), Fin.ext (congrArg Prod.snd hjl)⟩))⟩
      · obtain ⟨j, hj, hjl⟩ := List.getElem_of_mem hba
        exact ⟨⟨j, hlen ▸ hj⟩, Subtype.ext (Sym2.eq_iff.mpr
          (Or.inr ⟨Fin.ext (congrArg Prod.fst hjl), Fin.ext (congrArg Prod.snd hjl)⟩))⟩
  have hline (u v : Fin n) : H.lineGraph.Adj (φ u) (φ v) ↔ u ≠ v ∧ Meet (lab u) (lab v) := by
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    refine and_congr hφ.ne_iff ?_
    simp only [φ, Sym2.mem_iff]
    constructor
    · rintro ⟨x, hx | hx, hy | hy⟩ <;> rw [hx] at hy <;> simp only [Fin.mk.injEq] at hy
      · exact Or.inl hy
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr (Or.inl hy))
      · exact Or.inr (Or.inr (Or.inr hy))
    · rintro (h | h | h | h)
      · exact ⟨_, Or.inl rfl, Or.inl (Fin.ext h)⟩
      · exact ⟨_, Or.inl rfl, Or.inr (Fin.ext h)⟩
      · exact ⟨_, Or.inr rfl, Or.inl (Fin.ext h)⟩
      · exact ⟨_, Or.inr rfl, Or.inr (Fin.ext h)⟩
  refine ⟨k, H, ⟨{ toEquiv := Equiv.ofBijective φ ⟨hφ, hsurj⟩, map_rel_iff' := ?_ }⟩⟩
  intro u v
  rw [hadj]
  exact hline u v

private theorem rooted_of_isLineGraph {i : Inst} (hw : HamiltonianCycleUndirected.WellFormed i)
    (h : MetaMathlibExt.SimpleGraph.IsLineGraph (Graph i)) :
    ∃ L : List (ℕ × ℕ), Rooted i L ∧ ∀ l ∈ L, l.2 < 2 * i.1 := by
  classical
  obtain ⟨n, es⟩ := i
  obtain ⟨k, H, ⟨φ⟩⟩ := h
  -- The root edge of a vertex has a smaller and a larger endpoint, and no other member.
  have hd (v : Fin n) :
      (φ v).1.inf < (φ v).1.sup ∧ ∀ x, x ∈ (φ v).1 ↔ x = (φ v).1.inf ∨ x = (φ v).1.sup := by
    have he : s((φ v).1.inf, (φ v).1.sup) = (φ v).1 := Sym2.sortEquiv.symm_apply_apply _
    refine ⟨(Sym2.inf_le_sup _).lt_of_ne fun h => H.not_isDiag_of_mem_edgeSet (φ v).2
      (he ▸ Sym2.mk_isDiag_iff.mpr h), fun x => ?_⟩
    have hx := Sym2.mem_iff (a := x) (b := (φ v).1.inf) (c := (φ v).1.sup)
    rwa [he] at hx
  -- Rank the endpoints in use among themselves, so that the labels stay below `2 n`.
  set S : Finset (Fin k) := Finset.univ.biUnion fun v : Fin n => {(φ v).1.inf, (φ v).1.sup}
    with hS
  have hinf (v : Fin n) : (φ v).1.inf ∈ S :=
    Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, by simp⟩
  have hsup (v : Fin n) : (φ v).1.sup ∈ S :=
    Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, by simp⟩
  have hcard : S.card ≤ 2 * n := by
    calc S.card ≤ ∑ v : Fin n, ({(φ v).1.inf, (φ v).1.sup} : Finset (Fin k)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _v : Fin n, 2 :=
          Finset.sum_le_sum fun v _ => (Finset.card_insert_le _ _).trans (by simp)
      _ = 2 * n := by simp [mul_comm]
  set rank : Fin k → ℕ := fun x => (S.filter (· < x)).card with hrank
  have hmono {x y : Fin k} (hx : x ∈ S) (hxy : x < y) : rank x < rank y := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).mpr
      ⟨x, by simp [hx, hxy], by simp⟩)
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans hxy⟩
  have hrinj {x y : Fin k} (hx : x ∈ S) (hy : y ∈ S) (h : rank x = rank y) : x = y := by
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · exact absurd h (hmono hx hxy).ne
    · exact hxy
    · exact absurd h (hmono hy hxy).ne'
  have hrlt {x : Fin k} (hx : x ∈ S) : rank x < 2 * n :=
    (Finset.card_lt_card (Finset.filter_ssubset (p := (· < x)).mpr ⟨x, hx, lt_irrefl x⟩)).trans_le
      hcard
  let lab : Fin n → ℕ × ℕ := fun v => (rank (φ v).1.inf, rank (φ v).1.sup)
  -- Labels meet exactly when the root edges share an endpoint.
  have hmeet (u v : Fin n) :
      Meet (lab u) (lab v) ↔ ∃ x, x ∈ (φ u : Sym2 (Fin k)) ∧ x ∈ (φ v : Sym2 (Fin k)) := by
    simp only [(hd u).2, (hd v).2, lab]
    constructor
    · rintro (h | h | h | h)
      · exact ⟨_, Or.inl rfl, Or.inl (hrinj (hinf u) (hinf v) h)⟩
      · exact ⟨_, Or.inl rfl, Or.inr (hrinj (hinf u) (hsup v) h)⟩
      · exact ⟨_, Or.inr rfl, Or.inl (hrinj (hsup u) (hinf v) h)⟩
      · exact ⟨_, Or.inr rfl, Or.inr (hrinj (hsup u) (hsup v) h)⟩
    · rintro ⟨x, hx | hx, hy | hy⟩ <;> rw [hx] at hy <;> rw [hy]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  have hinj : Function.Injective lab := by
    intro u v huv
    simp only [lab, Prod.mk.injEq] at huv
    exact φ.injective (Subtype.ext (Sym2.inf_eq_inf_and_sup_eq_sup.mp
      ⟨hrinj (hinf u) (hinf v) huv.1, hrinj (hsup u) (hsup v) huv.2⟩))
  have hadj (u v : Fin n) : (Graph (n, es)).Adj u v ↔ u ≠ v ∧ Meet (lab u) (lab v) := by
    rw [← φ.map_adj_iff, SimpleGraph.lineGraph_adj_iff_exists, φ.injective.ne_iff, hmeet]
  have hget (j : ℕ) (hj : j < n) : (List.ofFn lab).getD j (0, 0) = lab ⟨j, hj⟩ := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]
  refine ⟨List.ofFn lab, ⟨by simp, ?_, (List.nodup_ofFn).mpr hinj, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_ofFn, forall_exists_index]
    rintro _ v rfl
    exact hmono (hinf v) (hd v).1
  · intro e he
    obtain ⟨b₁, b₂, hne, -⟩ := hw.2.2 e he
    rw [hget _ b₁, hget _ b₂]
    refine ((hadj ⟨e.1, b₁⟩ ⟨e.2, b₂⟩).mp ?_).2
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
  · simp only [List.mem_ofFn, forall_exists_index]
    rintro _ u rfl _ v rfl hne hm
    obtain ⟨-, he | he⟩ := (hadj u v).mpr ⟨fun h => hne (h ▸ rfl), hm⟩ <;>
      refine ⟨_, he, ?_⟩ <;> dsimp only <;> rw [hget _ u.2, hget _ v.2]
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · simp only [List.mem_ofFn, forall_exists_index]
    rintro _ v rfl
    exact hrlt (hsup v)

-- A Hamiltonian graph has no isolated vertex, so every vertex is an endpoint of a listed edge.
private theorem le_of_feasible {i : Inst} (hf : HamiltonianCycleUndirectedFeasible i) :
    i.1 ≤ 2 * i.2.length := by
  obtain ⟨n, es⟩ := i
  obtain ⟨h₃, hH⟩ := hf
  change 3 ≤ n at h₃
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨a, p, hp⟩ := hH (by simp only [Fintype.card_fin]; omega)
  have hcov : Finset.range n ⊆ (es.map Prod.fst ++ es.map Prod.snd).toFinset := by
    intro v hv
    rw [Finset.mem_range] at hv
    obtain ⟨u, hu⟩ := hp.connected.preconnected.exists_adj_of_nontrivial (⟨v, hv⟩ : Fin n)
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hu
    simp only [List.mem_toFinset, List.mem_append, List.mem_map]
    rcases hu.2 with h | h
    · exact Or.inl ⟨_, h, rfl⟩
    · exact Or.inr ⟨_, h, rfl⟩
  have h := (Finset.card_le_card hcov).trans (List.toFinset_card_le _)
  simp only [Finset.card_range, List.length_append, List.length_map] at h
  change n ≤ 2 * es.length
  omega

/-! ### A Hamiltonian tour and a labelling as a single certificate -/

-- List the starting vertex again at the end. The tail must list n distinct vertices.
private def Tour (i : Inst) (t : List ℕ) : Prop :=
  2 < i.1 ∧ t.length = i.1 + 1 ∧ (∀ v ∈ t, v < i.1) ∧ t.headD 0 = t.getLastD 0 ∧
    t.tail.Nodup ∧ t.IsChain fun a b => a ≠ b ∧ ((a, b) ∈ i.2 ∨ (b, a) ∈ i.2)

private theorem tour_map (i : Inst) {l : List (Fin i.1)} (hne : l ≠ []) :
    Tour i (l.map Fin.val) ↔ 3 ≤ i.1 ∧ l.length = i.1 + 1 ∧ l.head hne = l.getLast hne ∧
      l.tail.Nodup ∧ l.IsChain (Graph i).Adj := by
  have hm : l.map Fin.val ≠ [] := mt List.map_eq_nil_iff.mp hne
  simp only [Tour, List.length_map, List.forall_mem_map, Fin.isLt, implies_true, true_and,
    List.headD_eq_head?_getD, List.getLastD_eq_getLast?, List.head?_eq_some_head hm,
    List.getLast?_eq_some_getLast hm, Option.getD_some, List.head_map, List.getLast_map,
    Fin.val_inj, ← List.map_tail, List.nodup_map_iff Fin.val_injective, List.isChain_map,
    Fin.val_ne_iff]
  rfl

private theorem feasible_of_tour {i : Inst} {t : List ℕ} (ht : Tour i t) :
    HamiltonianCycleUndirectedFeasible i := by
  obtain ⟨l, rfl⟩ : ∃ l : List (Fin i.1), l.map Fin.val = t := by
    refine ⟨t.pmap Fin.mk ht.2.2.1, ?_⟩
    rw [List.map_pmap, List.pmap_eq_map]; exact List.map_id _
  have hne : l ≠ [] := List.ne_nil_of_length_eq_add_one (n := i.1) (by simpa using ht.2.1)
  obtain ⟨h₃, hlen, hclosed, hnd, hadj⟩ := (tour_map i hne).mp ht
  let p := (SimpleGraph.Walk.ofSupport l hne hadj).copy rfl hclosed.symm
  have hp : p.length = i.1 := by simp [p, hlen]
  refine ⟨h₃, fun _ => ⟨_, p, ?_⟩⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq,
    SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length, hp, Fintype.card_fin]
  refine ⟨⟨?_, h₃⟩, rfl⟩
  rw [SimpleGraph.Walk.isPath_def, p.support_tail_of_not_nil
    (SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega))]
  simpa [p] using hnd

private theorem tour_of_feasible {i : Inst} (hf : HamiltonianCycleUndirectedFeasible i) :
    ∃ t, Tour i t := by
  obtain ⟨h₃, hH⟩ := hf
  obtain ⟨v, p, hp⟩ := hH (by rw [Fintype.card_fin]; omega)
  exact ⟨p.support.map Fin.val, (tour_map i p.support_ne_nil).mpr ⟨h₃,
    by simp [hp.length_eq], by simp, hp.isCycle.support_nodup, p.isChain_adj_support⟩⟩

private def check (q : Inst × List ℕ × List (ℕ × ℕ)) : Bool :=
  @decide (HamiltonianCycleUndirected.WellFormed q.1)
      (by unfold HamiltonianCycleUndirected.WellFormed; infer_instance) &&
    @decide (Tour q.1 q.2.1) (by unfold Tour; infer_instance) &&
    @decide (Rooted q.1 q.2.2) (by unfold Rooted; infer_instance)

attribute [local fun_prop] PolyRaw.zip

private theorem polyCheck : PolyRaw check := by
  have chain (t : List ℕ) (es : List (ℕ × ℕ)) :
      decide (t.IsChain fun a b => a ≠ b ∧ ((a, b) ∈ es ∨ (b, a) ∈ es)) =
        (t.dropLast.zip t.tail).all fun e =>
          decide (e.1 ≠ e.2 ∧ ((e.1, e.2) ∈ es ∨ (e.2, e.1) ∈ es)) := by
    rw [Bool.eq_iff_iff]
    simp [List.isChain_iff_forall₂, List.forall₂_iff_zip, Prod.forall]
  unfold check HamiltonianCycleUndirected.WellFormed Tour Rooted Meet
  simp only [↓Bool.decide_and, ↓List.decide_forall_mem, ↓List.decide_exists_mem, ↓chain,
    ↓Bool.decide_or, ne_eq, decide_not, imp_iff_not_or, ← List.dedup_eq_self,
    List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD,
    List.dropLast_eq_take, ← List.drop_one]
  fun_prop

/-! ### Membership in NP -/

/-- **HAMILTONIAN CIRCUIT on line graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem lineGraphHamiltonianCircuit_mem_NP :
    lineGraphHamiltonianCircuitDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
    (polyCanonical_prod polyCanonical_nat hc) (polyDecodable_prod polyDecodable_nat hd)
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat) hc)
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) hd) ?_ polyCheck ?_
    (Polynomial.C 64 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    unfold lineGraphHamiltonianCircuitDec
    cases bitDecode (α := Inst) x <;> simp
  · intro i c h
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    obtain ⟨hw, ht, hL⟩ := h
    exact ⟨⟨hw, isLineGraph_of_rooted hw hL⟩, feasible_of_tour ht⟩
  · rintro i ⟨⟨hw, hl⟩, hf⟩
    obtain ⟨t, ht⟩ := tour_of_feasible hf
    obtain ⟨L, hL, hlt⟩ := rooted_of_isLineGraph hw hl
    refine ⟨(t, L), by simp [check, hw, ht, hL], ?_⟩
    -- The tour uses n + 1 indices below n. The n labels chosen above have endpoints below 2n.
    have hn : i.1 ≤ 2 * (bitEncode i).length := by
      rw [length_bitEncode_prod]
      exact (le_of_feasible hf).trans (Nat.mul_le_mul_left _
        ((length_le_length_bitEncode i.2).trans (Nat.le_add_left _ _)))
    have htlen := length_bitEncode_list_le (l := t) (m := i.1) fun v hv => by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (size_le_self v).trans (ht.2.2.1 v hv).le
    have hLlen := length_bitEncode_list_le (l := L) (m := 6 * i.1 + 1) fun l hl => by
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      have := hL.2.1 l hl
      have := hlt l hl
      have := size_le_self l.1
      have := size_le_self l.2
      omega
    rw [ht.2.1] at htlen
    rw [hL.1] at hLlen
    simp only [length_bitEncode_prod (t, L), Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    nlinarith [Nat.mul_self_le_mul_self hn]

end MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianCircuit
