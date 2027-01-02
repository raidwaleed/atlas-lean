/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Verifying a Hamiltonian circuit in a 3-connected cubic bipartite graph

The certificate lists the vertices along a tour and the vertices of one colour. For every two
vertices, equal or not, a search in the graph without them must reach every remaining vertex from
every other. Since the tour lists each vertex once, all loops run over explicit lists, never up to
an unchecked binary vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

open SimpleGraph
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph
  HamiltonianCycleUndirectedFeasible)
open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded data -/

private abbrev Rows := List (ℕ × ℕ)
private abbrev Cert := List ℕ × List ℕ

private def edge (es : Rows) (u v : ℕ) : Bool := decide (u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es))

private def Circuit (es : Rows) (t : List ℕ) : Prop :=
  ∀ e ∈ t.zip (t.tail ++ t.take 1), edge es e.1 e.2

private def Cubic (es : Rows) (t : List ℕ) : Prop :=
  ∀ v ∈ t, (t.filter (edge es v)).length = 3

private def rest (t : List ℕ) (u v : ℕ) : List ℕ := t.filter fun w => decide (w ≠ u ∧ w ≠ v)

/-- One round of a search in `r`: the entries of `r` that lie in `s` or are joined by an entry of
`es` to an entry of `s`. -/
private def grow (es : Rows) (r s : List ℕ) : List ℕ :=
  r.filter fun v => s.any fun u => decide (v = u) || edge es v u

private def Robust (es : Rows) (t : List ℕ) : Prop :=
  ∀ u ∈ t, ∀ v ∈ t, ∀ a ∈ rest t u v, ∀ b ∈ rest t u v,
    b ∈ (grow es (rest t u v))^[t.length] [a]

private def Permutation (n : ℕ) (t : List ℕ) : Prop := t.length = n ∧ t.Nodup ∧ ∀ v ∈ t, v < n

private def Check (i : HamiltonianCycleUndirectedInstance) (c : Cert) : Prop :=
  HamiltonianCycleUndirected.WellFormed i ∧ 3 < i.1 ∧ Permutation i.1 c.1 ∧ Circuit i.2 c.1 ∧
    Robust i.2 c.1 ∧ Cubic i.2 c.1 ∧ ∀ e ∈ i.2, ¬(e.1 ∈ c.2 ↔ e.2 ∈ c.2)

/-! ### Its meaning in the graph -/

variable {n : ℕ} {G : SimpleGraph (Fin n)} {es : Rows} {l : List (Fin n)}

private theorem edge_iff {u v : Fin n} : edge es u v ↔ (Graph (n, es)).Adj u v := by
  simp [edge, Graph, Cslib.Complexity.Karp.edgeGraph, Fin.ext_iff]

private theorem circuit_iff {a : Fin n} : Circuit es ((a :: l).map Fin.val) ↔
    ((a :: l) ++ [a]).IsChain (Graph (n, es)).Adj := by
  rw [List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
  have h : ((a :: l).map Fin.val).tail ++ ((a :: l).map Fin.val).take 1 =
    (l ++ [a]).map Fin.val := by simp
  rw [Circuit, h, List.zip_map]
  simp only [List.forall_mem_map, Prod.map_fst, Prod.map_snd, edge_iff]
  simp

/-- A graph on `n > 3` vertices is Hamiltonian exactly when a list of `n` distinct vertices is a
chain of adjacent vertices that closes up. -/
private theorem hamiltonian_iff (hn : 3 < n) : G.IsHamiltonian ↔ ∃ a l,
    (a :: l).Nodup ∧ (a :: l).length = n ∧ ((a :: l) ++ [a]).IsChain G.Adj := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  constructor
  · intro h
    obtain ⟨u, v, p, hadj, hp, -⟩ := isHamiltonian_iff_exists_adj_and_isHamiltonian.mp h
    refine ⟨u, p.support.tail, ?_⟩
    rw [p.cons_tail_support]
    refine ⟨hp.isPath.support_nodup, by simpa using hp.length_support, ?_⟩
    simpa [Walk.support_concat] using (p.concat hadj.symm).isChain_adj_support
  · rintro ⟨a, l, hd, hl, hc⟩
    obtain ⟨hc, -, ha⟩ := List.isChain_append.mp hc
    let p := Walk.ofSupport (a :: l) (by simp) hc
    have hs : p.support = a :: l := Walk.support_ofSupport _ _
    have hp : p.length + 1 = n := by rw [← p.length_support, hs, hl]
    refine Walk.IsHamiltonian.isHamiltonian_of_adj (p := p) ?_ ?_ (by omega)
    · rw [Walk.isHamiltonian_iff_isPath_and_length_eq, Walk.isPath_def, hs]
      exact ⟨hd, by rw [Fintype.card_fin]; omega⟩
    · exact (ha _ (List.getLast_mem_getLast? _) _ (by simp)).symm

private theorem mem_search {S : Set (Fin n)} {r : List ℕ} (hr : ∀ x, x ∈ r ↔ ∃ b : S, b.1.1 = x)
    (a : S) (k : ℕ) (x : ℕ) : x ∈ (grow es r)^[k] [a.1.1] ↔
      ∃ b : S, b.1.1 = x ∧ ∃ p : ((Graph (n, es)).induce S).Walk b a, p.length ≤ k := by
  induction k generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨a, rfl, .nil, le_rfl⟩
    · rintro ⟨b, rfl, p, hp⟩
      rw [Walk.eq_of_length_eq_zero (Nat.le_zero.mp hp)]
  | succ k ih =>
    rw [Function.iterate_succ_apply', grow, List.mem_filter, hr]
    simp only [List.any_eq_true, ih, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨b, rfl⟩, _, ⟨c, rfl, p, hp⟩, h | h⟩
      · obtain rfl : b = c := Subtype.ext (Fin.ext h)
        exact ⟨b, rfl, p, by omega⟩
      · exact ⟨b, rfl, .cons (edge_iff.mp h) p, Nat.succ_le_succ hp⟩
    · rintro ⟨b, rfl, p, hp⟩
      refine ⟨⟨b, rfl⟩, ?_⟩
      cases p with
      | nil => exact ⟨_, ⟨a, rfl, .nil, by simp⟩, .inl rfl⟩
      | @cons _ c _ h q => exact ⟨_, ⟨c, rfl, q, by simpa using hp⟩, .inr (edge_iff.mpr h)⟩

private theorem robust_iff (hn : 3 < n) (hl : l.length = n) (hm : ∀ v, v ∈ l) :
    Robust es (l.map Fin.val) ↔ ∀ u v : Fin n,
      ((Graph (n, es)).induce (↑({u, v} : Finset (Fin n)) : Set (Fin n))ᶜ).Connected := by
  simp only [Robust, List.forall_mem_map, hm, true_imp_iff, List.length_map, hl]
  refine forall₂_congr fun u v => ?_
  set S : Set (Fin n) := (↑({u, v} : Finset (Fin n)))ᶜ
  have hr (x : ℕ) : x ∈ rest (l.map Fin.val) u v ↔ ∃ b : S, b.1.1 = x := by
    constructor
    · intro h
      obtain ⟨⟨a, -, rfl⟩, h⟩ : (∃ a ∈ l, a.val = x) ∧ x ≠ u.val ∧ x ≠ v.val := by
        simpa [rest] using h
      exact ⟨⟨a, by simpa [S, Fin.ext_iff] using h⟩, rfl⟩
    · rintro ⟨⟨a, ha⟩, rfl⟩
      simpa [rest, S, hm, Fin.ext_iff] using ha
  have hS : Nonempty S := by
    obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {u, v}) (t := .univ)
      (Finset.card_le_two.trans_lt (by simp; omega))
    exact ⟨x, hx⟩
  simp only [connected_iff, hS, and_true, Preconnected, hr, forall_exists_index,
    forall_apply_eq_imp_iff, mem_search hr]
  constructor
  · intro h a b
    obtain ⟨c, hc, p, -⟩ := h b a
    exact Subtype.ext (Fin.ext hc) ▸ p.reachable
  · intro h a b
    classical
    obtain ⟨p, hp⟩ := (h b a).exists_isPath
    exact ⟨b, rfl, p, hp.length_lt.le.trans ((Fintype.card_subtype_le _).trans (by simp))⟩

private theorem connected_iff_pairs (hn : 3 < n) (hG : G.Connected) : G.IsVertexConnected 3 ↔
    ∀ u v : Fin n, (G.induce (↑({u, v} : Finset (Fin n)) : Set (Fin n))ᶜ).Connected := by
  refine ⟨fun h u v => h.2 _ (Finset.card_le_two.trans_lt (by omega)), fun h =>
    ⟨by simpa using hn, fun S hS => ?_⟩⟩
  obtain hS | hS | hS : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  · rw [Finset.card_eq_zero.mp hS, Finset.coe_empty, Set.compl_empty]
    exact G.induceUnivIso.connected_iff.mpr hG
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hS
    rw [← Finset.pair_eq_singleton]
    exact h u u
  · obtain ⟨u, v, -, rfl⟩ := Finset.card_eq_two.mp hS
    exact h u v

open Classical in
private theorem cubic_iff (hd : l.Nodup) (hm : ∀ v, v ∈ l) :
    Cubic es (l.map Fin.val) ↔ (Graph (n, es)).IsRegularOfDegree 3 := by
  simp only [Cubic, List.forall_mem_map, hm, true_imp_iff, IsRegularOfDegree]
  refine forall_congr' fun v => ?_
  rw [List.filter_map, List.length_map, ← card_neighborFinset_eq_degree,
    ← List.toFinset_card_of_nodup (hd.filter _)]
  refine Eq.congr_left (congrArg _ (Finset.ext fun w => ?_))
  simp [hm, edge_iff]

private theorem mem_all (hd : l.Nodup) (hl : l.length = n) (v : Fin n) : v ∈ l := by
  rw [← List.mem_toFinset, Finset.eq_univ_of_card l.toFinset (by
    rw [List.toFinset_card_of_nodup hd, hl, Fintype.card_fin])]
  exact Finset.mem_univ v

/-- If every vertex has a neighbour, the order is at most twice the length of the edge list. -/
private theorem order_le (hr : ∀ v : Fin n, ∃ w, (Graph (n, es)).Adj v w) :
    n ≤ 2 * es.length := by
  have h : List.range n ⊆ es.map Prod.fst ++ es.map Prod.snd := by
    intro v hv
    obtain ⟨w, hw⟩ := hr ⟨v, List.mem_range.mp hv⟩
    simp only [← edge_iff, edge, decide_eq_true_eq] at hw
    simp only [List.mem_append, List.mem_map]
    exact hw.2.imp (fun h => ⟨_, h, rfl⟩) fun h => ⟨_, h, rfl⟩
  simpa [two_mul] using (List.subperm_of_subset List.nodup_range h).length_le

private theorem check_sound {i : HamiltonianCycleUndirectedInstance} {c : Cert} (h : Check i c) :
    WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  classical
  obtain ⟨n, es⟩ := i
  obtain ⟨t, s⟩ := c
  obtain ⟨hw, hn, ⟨hl, hd, hb⟩, ht, hc, hr, hs⟩ := h
  dsimp only at *
  lift t to List (Fin n) using hb
  rw [List.length_map] at hl
  replace hd := hd.of_map
  have hm := mem_all hd hl
  have hH : (Graph (n, es)).IsHamiltonian := by
    cases t with
    | nil => simp at hl; omega
    | cons a l => exact (hamiltonian_iff hn).mpr ⟨a, l, hd, hl, circuit_iff.mp ht⟩
  refine ⟨⟨hw, (connected_iff_pairs hn hH.connected).mpr ((robust_iff hn hl hm).mp hc), ?_, ?_⟩,
    hn.le, hH⟩
  · convert (cubic_iff hd hm).mp hr
  · refine (Coloring.mk (fun v : Fin n => decide (v.val ∈ s)) fun {u v} h he => ?_).colorable
    rw [decide_eq_decide] at he
    exact (of_decide_eq_true (edge_iff.mpr h)).2.elim (fun h => hs _ h he) fun h => hs _ h he.symm

private theorem check_complete {i : HamiltonianCycleUndirectedInstance} (hw : WellFormed i)
    (hf : HamiltonianCycleUndirectedFeasible i) : ∃ c : Cert, Check i c ∧
      (bitEncode c).length ≤ 3 * (i.1 * (2 * i.1 + 1)) + 1 := by
  classical
  obtain ⟨n, es⟩ := i
  obtain ⟨hw, hc, hr, ⟨C⟩⟩ := hw
  have hn : 3 < n := by simpa using hc.card_gt
  obtain ⟨a, l, hd, hl, ht⟩ := (hamiltonian_iff hn).mp hf.2
  have hm := mem_all hd hl
  have len (t : List (Fin n)) (ht : t.length ≤ n) :
      (bitEncode (t.map Fin.val)).length ≤ n * (2 * n + 1) := by
    refine (PolyRaw.length_encode_list_le _ n ?_).trans (Nat.mul_le_mul_right _ (by simpa using ht))
    simp only [List.forall_mem_map, BinaryNatEncoding.length_bitEncode]
    exact fun v _ => (Cslib.Complexity.PolyTimeKit.size_le_self _).trans v.isLt.le
  let s := (a :: l).filter fun v => C v = 0
  refine ⟨((a :: l).map Fin.val, s.map Fin.val),
    ⟨hw, hn, ⟨by simpa using hl, hd.map Fin.val_injective, by simp⟩, circuit_iff.mpr ht,
      (robust_iff hn hl hm).mpr ((connected_iff_pairs hn hf.2.connected).mp hc),
      (cubic_iff hd hm).mpr (by convert hr), ?_⟩, ?_⟩
  · intro e he
    obtain ⟨hu, hv, hne, -⟩ := hw.2.2 e he
    have hC := C.valid (edge_iff (u := ⟨e.1, hu⟩) (v := ⟨e.2, hv⟩).mp
      (decide_eq_true ⟨hne, .inl he⟩))
    have mem (v : Fin n) : v.val ∈ s.map Fin.val ↔ C v = 0 := by
      simp only [s, List.mem_map, List.mem_filter, decide_eq_true_eq, hm, true_and, Fin.val_inj,
        exists_eq_right]
    rw [mem ⟨e.1, hu⟩, mem ⟨e.2, hv⟩]
    omega
  · have h₁ := len _ hl.le
    have h₂ := len s ((List.length_filter_le _ _).trans hl.le)
    rw [PolyRaw.length_encode_prod]
    dsimp only
    omega

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.zip PolyRaw.tail

private theorem polyRaw_edge {α : Type} [BitstringEncoding α] {es : α → Rows} {u v : α → ℕ}
    (he : PolyRaw es) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw fun x => edge (es x) (u x) (v x) := by
  simp only [edge, Bool.decide_or, Bool.decide_and, decide_not, ne_eq]
  fun_prop

attribute [local fun_prop] polyRaw_edge

private theorem polyRaw_search {α : Type} [BitstringEncoding α] {es : α → Rows}
    {r t : α → List ℕ} {a : α → ℕ} (he : PolyRaw es) (hr : PolyRaw r) (ht : PolyRaw t)
    (ha : PolyRaw a) : PolyRaw fun x => (grow (es x) (r x))^[(t x).length] [a x] := by
  obtain ⟨p, hp⟩ := (PolyRaw.singleton ha).length_bound
  obtain ⟨q, hq⟩ := hr.length_bound
  refine PolyRaw.iterate_ctx (g := fun x s => grow (es x) (r x) s) (.singleton ha) ht ?_ (p + q)
    fun x k _ => ?_
  · unfold grow
    fun_prop
  · rw [Polynomial.eval_add]
    cases k with
    | zero => exact (hp x).trans (Nat.le_add_right _ _)
    | succ k =>
      rw [Function.iterate_succ_apply']
      exact ((Cslib.Complexity.PolyTimeKit.length_bitEncode_sublist List.filter_sublist).trans
        (hq x)).trans (Nat.le_add_left _ _)

attribute [local fun_prop] polyRaw_search

/-- **HAMILTONIAN CIRCUIT on 3-connected cubic bipartite graphs belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitThreeConnectedCubicBipartite_mem_NP :
    hamiltonianCircuitThreeConnectedCubicBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  have hV : PolyRaw fun z : HamiltonianCycleUndirectedInstance × Cert =>
      decide (Check z.1 z.2) := by
    unfold Check HamiltonianCycleUndirected.WellFormed Permutation Circuit Robust Cubic rest
    simp only [← List.dedup_eq_self, iff_iff_and_or_not_and_not, ↓List.decide_forall_mem,
      ↓Bool.decide_and, ↓Bool.decide_or, decide_not, ne_eq, Bool.decide_eq_true]
    fun_prop
  have hC := polyCanonical_list polyCanonical_nat
  have hD := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyCanonical_prod hC hC) (polyDecodable_prod hD hD) (fun x => ?_) hV
    (fun _ _ h => check_sound (of_decide_eq_true h))
    (Polynomial.C 30 * (Polynomial.X + 1) ^ 2) fun i ⟨hw, hf⟩ => ?_
  · cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x <;>
      simp [hamiltonianCircuitThreeConnectedCubicBipartiteDec, hx]
  · obtain ⟨c, hc, hlen⟩ := check_complete hw hf
    refine ⟨c, decide_eq_true hc, hlen.trans ?_⟩
    have h₁ : i.1 ≤ 2 * i.2.length := order_le fun v =>
      (degree_pos_iff_exists_adj _ v).mp (hw.2.2.1 v ▸ Nat.succ_pos 2)
    have h₂ := (PolyRaw.length_le_encode_list i.2).trans (PolyRaw.length_encode_snd_le i)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    nlinarith

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
