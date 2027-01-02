/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphsMemNP
import CSLibExt.Complexity.NPComplete.PathGraphCompletionMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.WalkPath

/-!
# Rooted directed path graph completion belongs to NP

A certificate lists the edges to add and has one row for each endpoint of an input edge. A row
holds the vertex, the label of the highest node of its path (the apex), and the labels of the
nodes on the root path to its lowest node. Labels increase away from the root, which has label
`0`. In the completed graph that a certificate describes, the vertices without a row are isolated.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletion

open _root_.SimpleGraph
open MetaMathlibExt BitstringEncoding
open IntervalGraphCompletionLineGraphs (Pair listed fill_bound support fills)
open PathGraphCompletion (Before ChainOf RootPath)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- A vertex, the label of its apex, and its chain: the labels on the root path to the lowest
node of its path. -/
private abbrev Row := ℕ × ℕ × List ℕ

/-- The edges to add, and the rows. -/
private abbrev Cert := List Pair × List Row

/-- Below each label they share, the labels in the chain of `x` are in the chain of `y`. If the
vertices differ and the apex of `x` has a label at most that of `y`, the chain of `x` contains the
apex of `y` when an input edge joins the vertices, and only when an input or an added edge does. -/
private def Fits (E F : List Pair) (x y : Row) : Prop :=
  Before x.2.2 y.2.2 ∧ (x.1 ≠ y.1 → x.2.1 ≤ y.2.1 → (listed E x.1 y.1 → y.2.1 ∈ x.2.2) ∧
    (y.2.1 ∈ x.2.2 → listed E x.1 y.1 ∨ listed F x.1 y.1))

/-- Every endpoint of an input edge has a row, every chain contains the root and its own apex, and
every two rows fit. -/
private def Checks (E F : List Pair) (L : List Row) : Prop :=
  (∀ e ∈ E, (∃ x ∈ L, x.1 = e.1) ∧ ∃ y ∈ L, y.1 = e.2) ∧
    ∀ x ∈ L, (0 ∈ x.2.2 ∧ x.2.1 ∈ x.2.2) ∧ ∀ y ∈ L, Fits E F x y

/-! ### Downward paths in a rooted tree -/

section Tree

variable {m : ℕ} {T : SimpleGraph (Fin m)} {r o u : Fin m}

/-- A walk that starts where a root path ends moves away from the root at every step exactly when
the two together form a path. -/
private theorem descends_iff (tree : T.IsTree) (p : T.Walk o u) :
    ∀ {g : T.Walk r o}, g.IsPath →
      ((∀ d ∈ p.darts, T.dist r d.fst < T.dist r d.snd) ↔ (g.append p).IsPath) := by
  induction p with
  | nil => simp
  | @cons o v u h p ih =>
    intro g hg
    have step : T.dist r o < T.dist r v ↔ (g.concat h).IsPath := by
      have := PathGraphCompletion.depth tree hg
      constructor
      · intro lt
        apply Walk.isPath_of_length_eq_dist
        have := h.diff_dist_adj (u := r)
        rw [Walk.length_concat]
        omega
      · intro hc
        rw [this, PathGraphCompletion.depth tree hc, Walk.length_concat]
        exact Nat.lt_succ_self _
    rw [← Walk.concat_append, Walk.darts_cons, List.forall_mem_cons, step]
    exact ⟨fun ⟨hc, hd⟩ => (ih hc).mp hd, fun hp =>
      ⟨hp.of_append_left, (ih hp.of_append_left).mpr hp⟩⟩

/-- A path that moves away from the root consists of the nodes of some root path that are at least
as far from the root as its first node. -/
private theorem exists_rootPath (tree : T.IsTree) {P : Finset (Fin m)}
    (h : ∃ (a b : Fin m) (p : T.Walk a b), p.IsPath ∧
      (∀ d ∈ p.darts, T.dist r d.fst < T.dist r d.snd) ∧ p.support.toFinset = P) :
    ∃ (o : Fin m) (Q : Finset (Fin m)), RootPath T r Q ∧ o ∈ Q ∧
      ∀ z, z ∈ P ↔ T.dist r o ≤ T.dist r z ∧ z ∈ Q := by
  obtain ⟨a, b, p, -, down, rfl⟩ := h
  obtain ⟨g, hg⟩ := tree.connected.exists_isPath r a
  have path := (descends_iff tree p hg).mp down
  have near := PathGraphCompletion.split_depth tree path
  refine ⟨a, _, ⟨b, _, path, rfl⟩, by simp, fun z => ?_⟩
  simp only [List.mem_toFinset, Walk.mem_support_append_iff]
  constructor
  · exact fun hz => ⟨((near z).2 hz).elim (fun h => h ▸ le_rfl) LT.lt.le, .inr hz⟩
  · rintro ⟨le, hz | hz⟩
    · rw [((near z).1 hz).resolve_right le.not_gt]
      exact p.start_mem_support
    · exact hz

end Tree

/-! ### Soundness -/

/-- Let every chain contain the root and its own apex, and let the chains agree below shared
labels. Then some rooted directed path graph joins distinct vertices `u` and `v` with `a u ≤ a v`
exactly when the chain of `u` contains `a v`. -/
private theorem realize {n : ℕ} (a : Fin n → ℕ) (C : Fin n → List ℕ)
    (good : ∀ v, 0 ∈ C v ∧ a v ∈ C v) (agree : ∀ u v, Before (C u) (C v)) :
    ∃ H : SimpleGraph (Fin n), IsRootedDirectedPathGraph H ∧
      ∀ u v, u ≠ v → a u ≤ a v → (H.Adj u v ↔ a v ∈ C u) := by
  obtain ⟨N, top⟩ := (Set.finite_iUnion fun v => (C v).finite_toSet).bddAbove
  -- `host` takes two chains per row.
  have chain (A) : ChainOf (List.ofFn fun v => (0, 0, C v, C v)) A ↔ ∃ v, A = C v := by
    simp [ChainOf, List.mem_ofFn, eq_comm]
  obtain ⟨T, tree, arm⟩ := PathGraphCompletion.host _ N fun A B hA hB => by
    obtain ⟨u, rfl⟩ := (chain A).mp hA
    obtain ⟨v, rfl⟩ := (chain B).mp hB
    exact agree u v
  let P (v : Fin n) : Finset (Fin (N + 1)) := {i | a v ≤ i ∧ i.val ∈ C v}
  have mem {v i} : i ∈ P v ↔ a v ≤ i ∧ i.val ∈ C v := by simp [P]
  let o (v : Fin n) : Fin (N + 1) :=
    ⟨a v, Nat.lt_succ_of_le (top (Set.mem_iUnion.mpr ⟨v, (good v).2⟩))⟩
  have own (v) : o v ∈ P v := mem.mpr ⟨le_rfl, (good v).2⟩
  refine ⟨⟨fun u v => u ≠ v ∧ (P u ∩ P v).Nonempty,
      ⟨fun _ _ h => ⟨h.1.symm, Finset.inter_comm (P _) _ ▸ h.2⟩⟩, ⟨fun _ h => h.1 rfl⟩⟩,
    ⟨N + 1, T, 0, tree, P, fun v => ?_, fun u v ne => and_iff_right ne⟩,
    fun u v ne le => (and_iff_right ne).trans ⟨fun ⟨i, hi⟩ => ?_, fun h =>
      ⟨o v, Finset.mem_inter.mpr ⟨mem.mpr ⟨le, h⟩, own v⟩⟩⟩⟩
  · obtain ⟨k, hk, last⟩ := Finset.exists_max_image (P v) id ⟨_, own v⟩
    have hk := mem.mp hk
    have arm := arm _ ((chain _).mpr ⟨v, rfl⟩)
    obtain ⟨g, hg, mg⟩ := arm 0 (o v) (good v).1 (good v).2 (Nat.zero_le _)
    obtain ⟨p, hp, mp⟩ := arm (o v) k (good v).2 hk.2 hk.1
    refine ⟨_, _, p.reverse, hp.reverse, (descends_iff tree _ hg.reverse).mpr
      (Walk.isPath_append_of_isPath hg.reverse hp.reverse fun i hi hj => ?_), ?_⟩
    · rw [Walk.support_reverse, List.mem_reverse] at hi hj
      exact Fin.ext (le_antisymm ((mg i).mp hi).2.2 ((mp i).mp hj).2.1)
    · ext i
      rw [List.mem_toFinset, Walk.support_reverse, List.mem_reverse, mp, mem]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, last i (mem.mpr h)⟩⟩
  · obtain ⟨hu, hv⟩ := Finset.mem_inter.mp hi
    rw [mem] at hu hv
    exact hv.1.eq_or_lt.elim (fun e => e ▸ hu.2) (agree v u _ hv.2 hu.2 _ (good v).2)

/-- A certificate that passes the checks and lists at most `K` edges gives a completion. -/
private theorem sound {n K : ℕ} {E F : List Pair} {L : List Row} (hc : Checks E F L)
    (hk : F.length ≤ K) : RootedDirectedPathGraphCompletionFeasible (n, E, K) := by
  obtain ⟨cover, rows⟩ := hc
  obtain ⟨b, top⟩ := (L.flatMap fun x => x.2.2).finite_toSet.bddAbove
  -- The path of a vertex without a row is a new leaf below the root.
  have pick (v : Fin n) : ∃ a C, ((v.val, a, C) ∈ L ∧ ∀ z ∈ C, z ≤ b) ∨
      (∀ x ∈ L, x.1 ≠ v) ∧ a = b + v + 1 ∧ C = [0, b + v + 1] := by
    by_cases h : ∃ y, (v.val, y) ∈ L
    · obtain ⟨y, hy⟩ := h
      exact ⟨_, _, .inl ⟨hy, fun z hz => top (List.mem_flatMap.mpr ⟨_, hy, hz⟩)⟩⟩
    · exact ⟨_, _, .inr ⟨fun x hx e => h ⟨x.2, e ▸ hx⟩, rfl, rfl⟩⟩
  choose a C sel using pick
  have good (v) : 0 ∈ C v ∧ a v ∈ C v := by
    rcases sel v with ⟨h, -⟩ | ⟨-, ha, hC⟩
    · exact (rows _ h).1
    · simp [ha, hC]
  have agree (u v) : Before (C u) (C v) := by
    rcases sel u with ⟨hu, _⟩ | ⟨-, -, hu⟩ <;> rcases sel v with ⟨hv, _⟩ | ⟨-, -, hv⟩
    · exact ((rows _ hu).2 _ hv).1
    all_goals
      have := good u
      have := good v
      unfold Before
      grind
  obtain ⟨H, hH, adj⟩ := realize a C good agree
  let G := Graph (n, E, K)
  have main {u v : Fin n} (ne : u ≠ v) :
      (G.Adj u v → H.Adj u v) ∧ (H.Adj u v → G.Adj u v ∨ listed F u v) := by
    wlog le : a u ≤ a v generalizing u v
    · exact (this ne.symm (le_of_not_ge le)).imp (fun h e => (h e.symm).symm)
        fun h e => (h e.symm).imp .symm .symm
    have ne' := Fin.val_ne_of_ne ne
    rw [adj u v ne le, show G.Adj u v ↔ listed E u v from
      (fromRel_adj _ u v).trans (and_iff_right ne)]
    rcases sel u with ⟨hu, _⟩ | ⟨nu, hu⟩ <;> rcases sel v with ⟨hv, _⟩ | ⟨nv, hv⟩
    · exact ((rows _ hu).2 _ hv).2 ne' le
    all_goals
      have := good v
      have : listed E u v → (∃ x ∈ L, x.1 = u.val) ∧ ∃ y ∈ L, y.1 = v.val :=
        fun h => h.elim (cover _) fun h => (cover _ h).symm
      grind
  exact ⟨H, fun u v h => (main h.ne).1 h,
    (fill_bound fun u v h hn => ((main h.ne).2 h).resolve_left hn).trans hk, hH⟩

/-! ### Completeness and certificate length -/

/-- Numbers below the size of `S` suffice to label the apexes and chains of the vertices in `S`. -/
private theorem compress {n : ℕ} {H : SimpleGraph (Fin n)} (h : IsRootedDirectedPathGraph H)
    (S : Finset (Fin n)) : ∃ (a : Fin n → ℕ) (C : Fin n → List ℕ), ∀ v ∈ S,
      (0 ∈ C v ∧ a v ∈ C v) ∧ ((C v).length ≤ S.card ∧ ∀ z ∈ C v, z < S.card) ∧
        ∀ w ∈ S, Before (C v) (C w) ∧ (v ≠ w → a v ≤ a w → (H.Adj v w ↔ a w ∈ C v)) := by
  classical
  obtain ⟨m, T, r, tree, P, paths, edges⟩ := h
  choose o Q hQ own mem using fun v => exists_rootPath tree (paths v)
  obtain ⟨a, bound, inj, mono⟩ := PathGraphCompletion.number S fun v => T.dist r (o v)
  -- The label `0` belongs to a highest apex. Adding it to every chain creates no new meeting.
  let C (v : Fin n) := (List.range S.card).filter fun i => i = 0 ∨ ∃ w ∈ S, a w = i ∧ o w ∈ Q v
  have memC {v i} : i ∈ C v ↔ i < S.card ∧ (i = 0 ∨ ∃ w ∈ S, a w = i ∧ o w ∈ Q v) := by simp [C]
  refine ⟨a, C, fun v hv => ⟨⟨memC.mpr ⟨Finset.card_pos.mpr ⟨v, hv⟩, .inl rfl⟩,
    memC.mpr ⟨bound v hv, .inr ⟨v, hv, rfl, own v⟩⟩⟩, ⟨(List.length_filter_le _ _).trans
      List.length_range.le, fun z hz => (memC.mp hz).1⟩, fun w hw => ⟨?_, fun ne le => ?_⟩⟩⟩
  · intro z hz hz' x hx lt
    rw [memC] at *
    refine ⟨hx.1, hx.2.imp_right fun ⟨i, hi, ei, qi⟩ => ⟨i, hi, ei, ?_⟩⟩
    obtain ⟨j, hj, ej, qj⟩ := hz.2.resolve_left (by omega)
    obtain ⟨j', hj', ej', qj'⟩ := hz'.2.resolve_left (by omega)
    obtain rfl := inj hj hj' (ej.trans ej'.symm)
    exact PathGraphCompletion.shared tree (hQ v) (hQ w) qi qj qj' (mono _ hi _ hj (by omega))
  · rw [edges v w ne, memC]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨zv, zw⟩ := Finset.mem_inter.mp hz
      rw [mem] at zv zw
      exact ⟨bound w hw, .inr ⟨w, hw, rfl,
        PathGraphCompletion.shared tree (hQ w) (hQ v) (own w) zw.2 zv.2 zw.1⟩⟩
    · rintro ⟨-, h⟩
      have pos : a w ≠ 0 := fun e => ne (inj hv hw (by omega))
      obtain ⟨j, hj, ej, qj⟩ := h.resolve_left pos
      obtain rfl := inj hj hw ej
      exact ⟨o j, Finset.mem_inter.mpr ⟨(mem ..).mpr ⟨mono _ hv _ hj le, qj⟩,
        (mem ..).mpr ⟨le_rfl, own j⟩⟩⟩

/-- A certificate is short if its lists have few entries and its numbers have few bits. -/
private theorem short {M : ℕ} {F : List Pair} {L : List Row} (hF : F.length ≤ M * M)
    (fs : ∀ e ∈ F, e.1.size ≤ M ∧ e.2.size ≤ M) (hL : L.length ≤ M)
    (ls : ∀ r ∈ L, r.1.size ≤ M ∧ r.2.1.size ≤ M ∧ r.2.2.length ≤ M ∧ ∀ z ∈ r.2.2, z.size ≤ M) :
    (bitEncode (F, L)).length ≤ 16 * (M + 1) ^ 3 := by
  have hf := (PolyRaw.length_encode_list_le F (3 * M + 1) fun e he => by
    have := fs e he
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega).trans (Nat.mul_le_mul_right _ hF)
  have hl := (PolyRaw.length_encode_list_le L (2 * M ^ 2 + 5 * M + 2) fun r hr => by
    obtain ⟨hv, ha, hC, hz⟩ := ls r hr
    have := (list_nat_encode_length_le r.2.2 M hz).trans (Nat.mul_le_mul_right _ hC)
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    nlinarith).trans (Nat.mul_le_mul_right _ hL)
  rw [PolyRaw.length_encode_prod]
  nlinarith

/-- Every well-formed yes-instance has a certificate that passes the checks, lists at most `K`
edges and has encoded length at most `16 * (m + 1) ^ 3`, where `m` is the length of the canonical
encoding of the instance. -/
private theorem complete {n K : ℕ} {E : List Pair} (hw : WellFormed (n, E, K))
    (hf : RootedDirectedPathGraphCompletionFeasible (n, E, K)) :
    ∃ c : Cert, (c.1.length ≤ K ∧ Checks E c.1 c.2) ∧
      (bitEncode c).length ≤ 16 * ((bitEncode (n, E, K)).length + 1) ^ 3 := by
  obtain ⟨H, sub, budget, paths⟩ := hf
  obtain ⟨S, small, ends⟩ := support (n := n) hw
  obtain ⟨F, paid, len, fs, charge⟩ := fills S (Graph (n, E, K)) H
  obtain ⟨a, C, good⟩ := compress paths S
  obtain ⟨few, bits⟩ : S.card ≤ (bitEncode (n, E, K)).length ∧
      n.size ≤ (bitEncode (n, E, K)).length := by
    have := PolyRaw.length_le_encode_list E
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have vertex {v} (hv : v < n) := (Nat.size_le_size hv.le).trans bits
  have label {z} (hz : z < S.card) : z.size ≤ (bitEncode (n, E, K)).length :=
    Nat.size_le.mpr ((hz.trans_le few).trans Nat.lt_two_pow_self)
  refine ⟨(F, S.toList.map fun v => (v.val, a v, C v)), ⟨paid.trans budget, fun e he => ?_, ?_⟩,
    short (len.trans (Nat.mul_le_mul few few)) (fun e he => (fs e he).imp vertex vertex)
      (by simpa using few) ?_⟩
  · obtain ⟨⟨u, hu, eu⟩, v, hv, ev⟩ := ends e he
    simp only [List.mem_map, Finset.mem_toList]
    exact ⟨⟨_, ⟨u, hu, rfl⟩, eu.symm⟩, _, ⟨v, hv, rfl⟩, ev.symm⟩
  · simp only [List.forall_mem_map, Finset.mem_toList]
    refine fun u hu => ⟨(good u hu).1, fun v hv => ⟨((good u hu).2.2 v hv).1, fun ne le => ?_⟩⟩
    have ne : u ≠ v := fun e => ne (congrArg Fin.val e)
    have orig : (Graph (n, E, K)).Adj u v ↔ listed E u v :=
      (fromRel_adj _ u v).trans (and_iff_right ne)
    rw [← ((good u hu).2.2 v hv).2 ne le, ← orig]
    exact ⟨fun h => sub h, fun h => or_iff_not_imp_left.mpr (charge u hu v hv h)⟩
  · simp only [List.forall_mem_map, Finset.mem_toList]
    intro v hv
    obtain ⟨⟨-, own⟩, ⟨len, lt⟩, -⟩ := good v hv
    exact ⟨vertex v.isLt, label (lt _ own), len.trans few, fun z hz => label (lt z hz)⟩

/-! ### The verifier -/

/-- The certificate `c` is valid for the instance `i`. -/
private def Accept (i : RootedDirectedPathGraphCompletionInstance) (c : Cert) : Prop :=
  WellFormed i ∧ c.1.length ≤ i.2.2 ∧ Checks i.2.1 c.1 c.2

private instance instDecidableBefore (A B : List ℕ) : Decidable (Before A B) := by
  unfold Before
  infer_instance

private instance instDecidableFits (E F : List Pair) (x y : Row) : Decidable (Fits E F x y) := by
  unfold Fits listed
  infer_instance

private instance instDecidableAccept (i : RootedDirectedPathGraphCompletionInstance) (c : Cert) :
    Decidable (Accept i c) := by
  unfold Accept WellFormed Checks
  infer_instance

attribute [local fun_prop] PolyRaw.le

private theorem polyAccept : PolyRaw fun q : RootedDirectedPathGraphCompletionInstance × Cert =>
    decide (Accept q.1 q.2) := by
  classical
  have imp (p q : Prop) [Decidable p] [Decidable q] [Decidable (p → q)] :
      decide (p → q) = (!decide p || decide q) := by simp [imp_iff_not_or]
  unfold Accept WellFormed Checks Fits Before listed
  simp only [Bool.decide_and, List.decide_forall_mem, List.decide_exists_mem, imp,
    Bool.decide_or, ne_eq, ← List.dedup_eq_self]
  fun_prop

/-- **ROOTED DIRECTED PATH GRAPH COMPLETION belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem rootedDirectedPathGraphCompletion_mem_NP :
    rootedDirectedPathGraphCompletionDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod cp cn))
    (polyDecodable_prod dn (polyDecodable_prod dp dn))
    (polyCanonical_prod cp (polyCanonical_list
      (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_list cn)))))
    (polyDecodable_prod dp (polyDecodable_list
      (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_list dn)))))
    (P := fun i => WellFormed i ∧ RootedDirectedPathGraphCompletionFeasible i) (fun x => ?_)
    polyAccept (fun i c h => ?_) (16 * (Polynomial.X + 1) ^ 3) fun ⟨n, E, K⟩ ⟨hw, hf⟩ => ?_
  · unfold rootedDirectedPathGraphCompletionDec
    cases bitDecode (α := RootedDirectedPathGraphCompletionInstance) x <;> simp
  · obtain ⟨hw, budget, hc⟩ := of_decide_eq_true h
    exact ⟨hw, sound hc budget⟩
  · obtain ⟨c, hc, len⟩ := complete hw hf
    exact ⟨c, decide_eq_true ⟨hw, hc⟩, by simpa using len⟩

end MetaMathlibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletion
