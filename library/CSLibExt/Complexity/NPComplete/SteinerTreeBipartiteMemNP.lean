/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerTreeDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.RangeFlatMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Unit-weight STEINER TREE on bipartite graphs belongs to NP

The certificate lists the endpoint pairs in input order, their colours, the selected pairs
and a table of vertices with depths. The verifier checks a two-colouring of the entire graph,
unit weights, and a budget on the number of selected pairs. The vertex table must cover the
terminals, have strictly increasing keys below the vertex count, and include a root such that
every other listed vertex has a listed neighbour of smaller depth along a selected edge.

Each yes-instance of bit length `m` has an accepted certificate of at most `213 * (m + 1)²`
bits. The verifier rejects undecodable inputs and certificates.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeBipartite

open SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

/-- Well-formedness of an instance: it is a well-formed STEINER TREE IN GRAPHS instance, every
edge has weight `1`, its graph is bipartite, it has at least one vertex, and `K` is positive. -/
@[expose] public def WellFormed (i : SteinerTreeInstance) : Prop :=
  SteinerTree.WellFormed i ∧ (∀ e ∈ i.2.1, e.2.2 = 1) ∧
    (SteinerTree.Graph i i.2.1).IsBipartite ∧ 0 < i.1 ∧ 0 < i.2.2.2

open Classical in
/-- STEINER TREE IN GRAPHS with unit weights on bipartite graphs as a decision problem over
bitstrings. -/
@[expose] public noncomputable def steinerTreeBipartiteDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SteinerTreeInstance) x with
  | some i => decide (WellFormed i ∧ SteinerTreeFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Rows := List (ℕ × ℕ)
private abbrev Certificate := Rows × Rows × Rows × Rows

private def unitEdge (p : ℕ × ℕ) : ℕ × ℕ × ℕ := (p.1, p.2, 1)

-- Read colour one from either endpoint column, then check the whole table against this map.
private def color (E C : Rows) (v : ℕ) : ℕ :=
  if (v, 1) ∈ (E.map Prod.fst).zip (C.map Prod.fst) ++ (E.map Prod.snd).zip (C.map Prod.snd)
  then 1 else 0

/-- Check the decoded instance and the four certificate tables. The terminal coverage and
rooted descent tests follow the criterion in `IntegrityPreservingCutMemNP`. -/
private def check (i : SteinerTreeInstance) (c : Certificate) : Bool :=
  let (E, C, T, R) := c
  let f := color E C
  decide ((R.map Prod.fst).Pairwise (· < ·)) &&
    (decide (E.map unitEdge = i.2.1) && decide (E.dedup = E) &&
    decide (E.map (fun p => (f p.1, f p.2)) = C) &&
    E.all (fun p => decide (p.1 < i.1) && decide (p.2 < i.1) && !decide (f p.1 = f p.2) &&
      !decide ((p.2, p.1) ∈ E)) &&
    decide (i.2.2.1.dedup = i.2.2.1) && decide (0 < i.1) && decide (0 < i.2.2.2) &&
    T.all (fun p => decide (p ∈ E)) && decide (T.length ≤ i.2.2.2) &&
    R.all (fun p => decide (p.1 < i.1)) && i.2.2.1.all (fun v => decide (v ∈ R.map Prod.fst)) &&
    R.any fun r => R.all fun p => decide (p.1 = r.1) || R.any fun q =>
      decide (q.2 < p.2) && (decide ((p.1, q.1) ∈ T) || decide ((q.1, p.1) ∈ T)))

private theorem graph_unit (i : SteinerTreeInstance) (E : Rows) :
    SteinerTree.Graph i (E.map unitEdge) = edgeGraph i.1 E := by
  rw [SteinerTree.Graph, List.map_map]
  change edgeGraph i.1 (E.map id) = _
  rw [List.map_id]

private theorem cost_unit (T : Rows) :
    ((T.map unitEdge).map fun e => e.2.2).sum = T.length := by
  simp [List.map_map, Function.comp_def, unitEdge, List.map_const', List.sum_replicate]

private theorem unit_inj : Function.Injective unitEdge := by
  intro p q h
  exact congrArg (fun e : ℕ × ℕ × ℕ => (e.1, e.2.1)) h

/-! ### Soundness -/

private theorem sound {i : SteinerTreeInstance} {c : Certificate} (h : check i c = true) :
    WellFormed i ∧ SteinerTreeFeasible i := by
  obtain ⟨n, L, U, K⟩ := i
  obtain ⟨E, C, T, R⟩ := c
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true, List.dedup_eq_self, and_assoc] at h
  obtain ⟨-, rfl, hd, -, he, hu, hn, hk, hs, hl, bound, cover, r, hr, step⟩ := h
  have valid : ∀ u ∈ U, u < n := by
    intro u h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (cover u h)
    exact bound p hp
  constructor
  · refine ⟨⟨hd.map unit_inj, ?_, ?_, hu, valid⟩, ?_, ?_, hn, hk⟩
    · intro e hem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hem
      obtain ⟨a, b, d, -⟩ := he p hp
      exact ⟨a, b, fun eq => d (congrArg (color E C) eq), Nat.zero_lt_one⟩
    · intro e hem f hfm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hem
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hfm
      rintro (h | h)
      · exact congrArg unitEdge (Prod.ext h.1 h.2)
      · exact ((he p hp).2.2.2 ((show q = (p.2, p.1) from Prod.ext h.2.symm h.1.symm) ▸ hq)).elim
    · exact List.forall_mem_map.mpr fun _ _ => rfl
    · rw [graph_unit]
      have h₂ (v : ℕ) : color E C v < 2 := by unfold color; split <;> decide
      refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨color E C v.val, h₂ _⟩) ?_⟩
      rintro v w ⟨-, h | h⟩ eq
      · exact (he _ h).2.2.1 (congrArg Fin.val eq)
      · exact (he _ h).2.2.1 (congrArg Fin.val eq.symm)
  · let F := E.filter fun p => decide (p ∈ T)
    have mem (p) : p ∈ F ↔ p ∈ T := by
      simp only [F, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun h => ⟨hs p h, h⟩⟩
    have sub : F.Sublist E := List.filter_sublist
    refine ⟨F.map unitEdge, sub.map _, ?_, valid, ?_⟩
    · rw [cost_unit]
      have hsub : F ⊆ T := fun {p} => (mem p).mp
      exact (List.subperm_of_subset (sub.nodup hd) hsub).length_le.trans hl
    · let root : Fin n := ⟨r.1, bound r hr⟩
      have walk (v : Fin n) (d : ℕ) (hv : (v.val, d) ∈ R) : (edgeGraph n F).Reachable v root := by
        induction d using Nat.strong_induction_on generalizing v with
        | ind d ih =>
          rcases step _ hv with e | ⟨q, hq, lt, edge⟩
          · exact (Fin.ext e : v = root) ▸ SimpleGraph.Reachable.refl v
          let w : Fin n := ⟨q.1, bound q hq⟩
          have tail := ih q.2 lt w hq
          by_cases eq : v = w
          · rwa [eq]
          have adj : (edgeGraph n F).Adj v w := ⟨eq, edge.imp (mem _).mpr (mem _).mpr⟩
          exact adj.reachable.trans tail
      have reach (a) (ha : a ∈ U) (h : a < n) : (edgeGraph n F).Reachable ⟨a, h⟩ root := by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (cover a ha)
        exact walk _ p.2 hp
      intro a ha ha' b hb hb'
      rw [graph_unit]
      exact (reach a ha ha').trans (reach b hb hb').symm

/-! ### Completeness and the bit bound -/

private theorem short {x : List Bool} {n K : ℕ} {E C T R : Rows} {U : List ℕ}
    (hx : bitDecode x = some (n, E.map unitEdge, U, K))
    (he : ∀ p ∈ E, p.1 ≤ n ∧ p.2 ≤ n) (lc : C.length = E.length)
    (bc : ∀ p ∈ C, p.1 ≤ n ∧ p.2 ≤ n) (ht : T.Sublist E)
    (lr : R.length ≤ 2 * T.length + 1) (br : ∀ p ∈ R, p.1 ≤ n ∧ p.2 ≤ n) :
    (bitEncode (E, C, T, R)).length ≤ 213 * (x.length + 1) ^ 2 := by
  have le : E.length ≤ x.length := by simpa using decoded_middle_list_length_le hx
  have sn : n.size ≤ x.length + 1 := by
    obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
    have h := encodeNat_decodeNat_succ_length_le p
    rw [BinaryNatEncoding.length_encodeNat, Option.some.inj hp] at h
    refine ((Nat.size_le_size (Nat.le_succ n)).trans h).trans ?_
    simp only [List.length_append, length_delimit]
    omega
  have lt := ht.length_le
  -- For these four tables each field is at most n, and each table has at most 2(m + 1) rows.
  have bound (A : Rows) (ha : A.length ≤ 2 * (x.length + 1))
      (hp : ∀ p ∈ A, p.1 ≤ n ∧ p.2 ≤ n) :
      (bitEncode A).length ≤ 30 * (x.length + 1) ^ 2 := by
    refine (PolyRaw.length_encode_list_le A (3 * (x.length + 1) + 1) ?_).trans ?_
    · intro p h
      rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode,
        BinaryNatEncoding.length_bitEncode]
      have := Nat.size_le_size (hp p h).1
      have := Nat.size_le_size (hp p h).2
      omega
    · apply (Nat.mul_le_mul_right _ ha).trans
      nlinarith
  have e := bound E (by omega) he
  have t := bound T (by omega) fun p h => he p (ht.subset h)
  have c := bound C (by omega) bc
  have r := bound R (by omega) br
  simp only [PolyRaw.length_encode_prod]
  nlinarith

private theorem complete {x : List Bool} {i : SteinerTreeInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : SteinerTreeFeasible i) :
    ∃ c : Certificate, check i c = true ∧ (bitEncode c).length ≤ 213 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨n, L, U, K⟩ := i
  have hl : ∃ E : Rows, E.map unitEdge = L := by
    refine ⟨L.map fun e => (e.1, e.2.1), ?_⟩
    rw [List.map_map]
    refine Eq.trans ?_ (List.map_id L)
    apply List.map_congr_left
    intro e h
    exact Prod.ext rfl (Prod.ext rfl (hw.2.1 e h).symm)
  obtain ⟨E, rfl⟩ := hl
  obtain ⟨⟨hd, he, hu, nd, ht⟩, -, hb, hn, hk⟩ := hw
  rw [graph_unit] at hb
  obtain ⟨g⟩ := hb
  let f (v : ℕ) : ℕ := if h : v < n then (g ⟨v, h⟩).val else 0
  have small (v) : f v < 2 := by
    unfold f
    split
    · exact Fin.isLt _
    · decide
  let C := E.map fun p => (f p.1, f p.2)
  have read (v : ℕ) (hv : v ∈ E.map Prod.fst ∨ v ∈ E.map Prod.snd) : color E C v = f v := by
    have one : (v, 1) ∈ (E.map Prod.fst).zip (C.map Prod.fst) ++
        (E.map Prod.snd).zip (C.map Prod.snd) ↔ f v = 1 := by
      simp only [C, List.map_map, Function.comp_def, List.zip_map', List.mem_append, List.mem_map,
        Prod.mk.injEq] at hv ⊢
      constructor
      · rintro (⟨p, -, rfl, h⟩ | ⟨p, -, rfl, h⟩) <;> exact h
      · intro h
        rcases hv with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
        · exact .inl ⟨p, hp, rfl, h⟩
        · exact .inr ⟨p, hp, rfl, h⟩
    have := small v
    unfold color
    rw [if_congr one rfl rfl]
    split <;> omega
  obtain ⟨W, hW, cost, -, reach⟩ := hf
  obtain ⟨T, hs, rfl⟩ := List.sublist_map_iff.mp hW
  rw [cost_unit] at cost
  let G := edgeGraph n T
  have root : ∃ r : Fin n, ∀ a ∈ U, ∀ h : a < n, G.Reachable ⟨a, h⟩ r := by
    by_cases h : ∃ a, a ∈ U
    · obtain ⟨a, ha⟩ := h
      refine ⟨⟨a, ht a ha⟩, fun v hv hv' => ?_⟩
      simpa only [graph_unit] using reach v hv hv' a ha (ht a ha)
    · exact ⟨⟨0, hn⟩, fun v hv => (h ⟨_, hv⟩).elim⟩
  obtain ⟨r, hr⟩ := root
  -- Use distances to the root as depths. Every other vertex in this component is an
  -- endpoint of a selected edge, even if the binary vertex count is much larger.
  let S := Finset.univ.filter fun v => G.Reachable v r
  let V := S.sort (· ≤ ·)
  have mem (v) : v ∈ V ↔ G.Reachable v r := by simp [V, S]
  let R := V.map fun v => (v.val, G.dist v r)
  have lr : R.length ≤ 2 * T.length + 1 := by
    have sub : V.map Fin.val ⊆ r.val :: (T.map Prod.fst ++ T.map Prod.snd) := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
      obtain ⟨p⟩ := (mem v).mp hv
      cases p with
      | nil => exact List.mem_cons_self
      | cons adj _ =>
        apply List.mem_cons_of_mem
        rcases adj.2 with e | e
        · exact List.mem_append_left _ (List.mem_map_of_mem e)
        · exact List.mem_append_right _ (List.mem_map_of_mem e)
    have len := (List.subperm_of_subset ((S.sort_nodup _).map Fin.val_injective) sub).length_le
    simpa [R, V, two_mul] using len
  refine ⟨(E, C, T, R), ?_, short hx ?_ (List.length_map ..) ?_ hs lr ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true, List.dedup_eq_self, and_assoc]
    refine ⟨?_, trivial, (List.nodup_map_iff unit_inj).mp hd, ?_, ?_, nd, hn, hk,
      fun _ h => hs.subset h, cost, ?_, ?_, _, List.mem_map_of_mem ((mem r).mpr (.refl _)), ?_⟩
    · exact List.pairwise_map.mpr (List.pairwise_map.mpr S.sortedLT_sort.pairwise)
    · exact List.map_congr_left fun p hp => Prod.ext (read _ (.inl (List.mem_map_of_mem hp)))
        (read _ (.inr (List.mem_map_of_mem hp)))
    · intro p hp
      obtain ⟨a, b, d, -⟩ := he _ (List.mem_map_of_mem hp)
      refine ⟨a, b, ?_, fun h => d ?_⟩
      · rw [read _ (.inl (List.mem_map_of_mem hp)), read _ (.inr (List.mem_map_of_mem hp))]
        change p.1 < n at a
        change p.2 < n at b
        simp only [f, dite_eq_left a, dite_eq_left b]
        exact Fin.val_ne_of_ne (g.valid ⟨fun eq => d (congrArg Fin.val eq), .inl hp⟩)
      · have eq := hu _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem h) (.inr ⟨rfl, rfl⟩)
        exact congrArg Prod.fst eq
    · exact List.forall_mem_map.mpr fun v _ => v.isLt
    · intro v hv
      exact List.mem_map.mpr ⟨_, List.mem_map_of_mem ((mem _).mpr (hr v hv (ht v hv))), rfl⟩
    · intro p hp
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
      obtain ⟨w, hw⟩ := ((mem v).mp hv).exists_walk_length_eq_dist
      cases w with
      | nil => exact .inl rfl
      | @cons _ u _ adj w =>
        refine .inr ⟨_, List.mem_map_of_mem ((mem u).mpr w.reachable), ?_, adj.2⟩
        exact hw ▸ Nat.lt_succ_of_le (SimpleGraph.dist_le w)
  · intro p hp
    obtain ⟨a, b, -⟩ := he _ (List.mem_map_of_mem hp)
    exact ⟨a.le, b.le⟩
  · have le (v) : f v ≤ n := (Nat.le_of_lt_succ (small v)).trans hn
    exact List.forall_mem_map.mpr fun p _ => ⟨le _, le _⟩
  · refine List.forall_mem_map.mpr fun v hv => ⟨v.isLt.le, ?_⟩
    obtain ⟨w, hw, len⟩ := ((mem v).mp hv).exists_path_of_dist
    simpa [len] using hw.length_lt.le

attribute [local fun_prop] PolyRaw.le PolyRaw.zip

private theorem polyCheck :
    PolyRaw (fun z : SteinerTreeInstance × Certificate => check z.1 z.2) := by
  unfold check color unitEdge
  refine PolyRaw.and_comp ?_ ?_
  · refine (PolyRaw.listPairwise (R := fun _ a b => decide (a < b))
      (h := fun z : SteinerTreeInstance × Certificate => z.2.2.2.2.map Prod.fst)
      (by fun_prop) (by fun_prop)).congr fun z => ?_
    simp
  · fun_prop

/-- **STEINER TREE IN GRAPHS with unit weights on bipartite graphs belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem steinerTreeBipartite_mem_NP :
    steinerTreeBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have rows := polyCanonical_list (polyCanonical_prod c c)
  have dec := polyDecodable_list (polyDecodable_prod d d)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ SteinerTreeFeasible i)
    (polyCanonical_prod c (polyCanonical_prod (polyCanonical_list (polyCanonical_prod c
      (polyCanonical_prod c c))) (polyCanonical_prod (polyCanonical_list c) c)))
    (polyDecodable_prod d (polyDecodable_prod (polyDecodable_list (polyDecodable_prod d
      (polyDecodable_prod d d))) (polyDecodable_prod (polyDecodable_list d) d)))
    (polyCanonical_prod rows (polyCanonical_prod rows (polyCanonical_prod rows rows)))
    (polyDecodable_prod dec (polyDecodable_prod dec (polyDecodable_prod dec dec)))
    ?_ polyCheck (fun _ _ => sound) (Polynomial.C 213 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    unfold steinerTreeBipartiteDec
    cases h : bitDecode (α := SteinerTreeInstance) x <;> simp
  · rintro i ⟨hw, hf⟩
    simpa using complete (bitDecode_bitEncode i) hw hf

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeBipartite
