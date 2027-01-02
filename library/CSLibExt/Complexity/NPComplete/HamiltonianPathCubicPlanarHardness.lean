/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HamiltonianPathCubicPlanarMemNP
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBipartiteBiconnectedHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# HAMILTONIAN PATH on cubic planar graphs is NP-hard

SAT reduces to every decision problem that rejects the instance without vertices and agrees with
HAMILTONIAN CIRCUIT on cubic planar bipartite graphs
(`HamiltonianCircuitCubicPlanarBipartiteBiconnected.satDec_polyManyOneRed_of_agree`). So it is
enough to send the instance without vertices to a no-instance and to turn a cubic planar graph `G`
into a cubic planar graph `H` that has a Hamiltonian path if and only if `G` has a Hamiltonian
cycle.

To get `H`, replace the vertex `0` of `G` by a gadget with 15 vertices. The *ports* `0`, `1`, `2` of
the gadget take over the three edges at the old vertex. Its vertex `3` is joined to the three ports
and its vertex `4` to the ports `1` and `2`. A dead end is attached to port `0` and another one to
the vertex `4`. A dead end is a complete graph on four vertices with one edge subdivided, and the
vertex that subdivides the edge is attached.

* A dead end has a single edge to the rest of `H`, so it contains an end of every Hamiltonian path.
  Hence both ends of the path lie in the gadget. The path uses each of the three edges between the
  gadget and the old vertices at most once, so it visits the old vertices in one go. Together with
  the vertex `0`, this part of the path is a Hamiltonian cycle of `G`. Conversely, for any two ports
  the gadget has two disjoint paths, each from a dead end to one of these ports, that visit all its
  vertices.
* For planarity, `SimpleGraph.VisibleOrder` replaces a drawing by two orders of the vertices. The
  gadget takes the place of the vertex `0` in both orders. For each of the `24 * 24` ways to order
  the vertex `0` and its three neighbours, one of twelve arrangements of the gadget works. The
  kernel checks this.

This is not the reduction of the cited paper.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubicPlanar

open BitstringEncoding Cslib.Complexity.PolynomialEncoding
open HamiltonianCycleUndirected (WellFormed Graph HamiltonianCycleUndirectedFeasible)

/-- The edges of the gadget. The vertices `5, …, 9` form the dead end at port `0`, and the vertices
`10, …, 14` form the one at the vertex `4`. -/
private def net : List (ℕ × ℕ) :=
  [(0, 3), (1, 3), (2, 3), (1, 4), (2, 4), (0, 5), (5, 6), (5, 8), (6, 7), (6, 9), (7, 8), (7, 9),
    (8, 9), (4, 10), (10, 11), (10, 13), (11, 12), (11, 14), (12, 13), (12, 14), (13, 14)]

/-- Two vertices of the gadget are adjacent. -/
private abbrev Link (k l : Fin 15) : Prop := (k.val, l.val) ∈ net ∨ (l.val, k.val) ∈ net

/-- The port `j` as a vertex of the gadget. -/
private abbrev port (j : Fin 3) : Fin 15 := ⟨j, by omega⟩

/-- `H` is the graph `G` with the gadget in place of the vertex `0`. The vertex `u : Fin m` of `H`
is the vertex `u + 1` of `G`. The neighbours of `0` in `G` are the vertices `b j`, and in `H` the
vertex `b j` is joined to port `j`. -/
private structure Expansion {m : ℕ} (G : SimpleGraph (Fin (m + 1))) (b : Fin 3 → Fin m)
    (H : SimpleGraph (Fin 15 ⊕ Fin m)) : Prop where
  inj : b.Injective
  nbr : ∀ u, G.Adj 0 u.succ ↔ ∃ j, b j = u
  new : ∀ k l, H.Adj (.inl k) (.inl l) ↔ Link k l
  leg : ∀ k u, H.Adj (.inl k) (.inr u) ↔ ∃ j, k = port j ∧ b j = u
  old : ∀ u w, H.Adj (.inr u) (.inr w) ↔ G.Adj u.succ w.succ

/-! ### Hamiltonian paths -/

/-- The sequence `g 0, …, g (m - 1)` lists the vertices other than `0` along a Hamiltonian cycle
that starts at `0`. -/
private def Round {m : ℕ} (G : SimpleGraph (Fin (m + 1))) (g : ℕ → Fin m) : Prop :=
  (∀ i < m, ∀ j < m, g i = g j → i = j) ∧ G.Adj 0 (g 0).succ ∧ G.Adj 0 (g (m - 1)).succ ∧
    ∀ i, i + 1 < m → G.Adj (g i).succ (g (i + 1)).succ

private theorem isHamiltonian_iff_round {m : ℕ} {G : SimpleGraph (Fin (m + 1))} (hm : 2 ≤ m) :
    G.IsHamiltonian ↔ ∃ g, Round G g := by
  constructor
  · intro h
    have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨p, hp⟩ := h.exists_isHamiltonianCycle 0
    have hl : p.length = m + 1 := by simpa using hp.length_eq
    have hz : p.getVert (m + 1) = 0 := (congrArg p.getVert hl).symm.trans p.getVert_length
    have hi {i j} (hi : i ≤ m) (hj : j ≤ m) (h : p.getVert (i + 1) = p.getVert (j + 1)) : i = j :=
      Nat.succ_injective (hp.isCycle.getVert_injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h)
    have h0 {i} (hm : i < m) : p.getVert (i + 1) ≠ 0 := fun h =>
      hm.ne (hi hm.le le_rfl (h.trans hz.symm))
    have : NeZero m := ⟨by omega⟩
    let g (i : ℕ) : Fin m := if h : i < m then (p.getVert (i + 1)).pred (h0 h) else 0
    have hg {i} (h : i < m) : (g i).succ = p.getVert (i + 1) := by simp [g, h]
    refine ⟨g, fun i hm j hj h => hi hm.le hj.le (by rw [← hg hm, ← hg hj, h]), ?_, ?_,
      fun i h => ?_⟩
    · simpa [hg (by omega : 0 < m)] using p.adj_getVert_succ (i := 0) (by omega)
    · have := p.adj_getVert_succ (i := m) (by omega)
      rw [hz] at this
      rw [hg (by omega), Nat.sub_add_cancel (by omega)]
      exact this.symm
    · rw [hg (by omega), hg h]
      exact p.adj_getVert_succ (by omega)
  · rintro ⟨g, hi, h0, h1, ha⟩
    let l := 0 :: (List.range m).map fun i => (g i).succ
    have hc : l.IsChain G.Adj := by
      refine List.isChain_iff_getElem.mpr fun i h => ?_
      rcases i with _ | i
      · simpa [l] using h0
      · simpa [l] using ha i (by simpa [l] using h)
    have hd : l.Nodup := by
      refine List.nodup_cons.mpr ⟨by simp [Fin.succ_ne_zero], (List.nodup_map_iff_inj_on
        List.nodup_range).mpr fun i h j h' e => hi i ?_ j ?_ (Fin.succ_injective _ e)⟩ <;>
      simpa using ‹_ ∈ List.range m›
    refine SimpleGraph.Walk.IsHamiltonian.isHamiltonian_of_adj
      (p := SimpleGraph.Walk.ofSupport l (List.cons_ne_nil _ _) hc) ?_ ?_ ?_
    · rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq, SimpleGraph.Walk.isPath_def,
        SimpleGraph.Walk.support_ofSupport, SimpleGraph.Walk.length_ofSupport]
      exact ⟨hd, by simp [l]⟩
    · have : l.getLast (List.cons_ne_nil _ _) = (g (m - 1)).succ := by
        rw [List.getLast_eq_getElem]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
        simp [l]
      rw [this]
      exact h1
    · rw [SimpleGraph.Walk.length_ofSupport]
      simp [l]
      omega

/-- The part of a Hamiltonian path before the old vertices, if the path leaves the gadget at port
`i` and comes back at port `j`. -/
private def front (i j : Fin 3) : List (Fin 15) :=
  if i < j then [8, 9, 7, 6, 5, 0] ++ if i = 0 then [] else [3, 1]
  else [13, 14, 12, 11, 10, 4] ++ if j = 0 then (if i = 1 then [2, 3, 1] else [1, 3, 2]) else [2]

/-- The part of that path after the old vertices. -/
private def back (i j : Fin 3) : List (Fin 15) := (front j i).reverse

private theorem front_back :
    (∀ i j : Fin 3, i ≠ j → (front i j).IsChain Link ∧ (front i j).getLast? = some (port i)) ∧
    (∀ i j : Fin 3, i ≠ j → (back i j).IsChain Link ∧ (back i j).head? = some (port j)) ∧
    ∀ i j : Fin 3, i ≠ j → (front i j ++ back i j).Nodup ∧ ∀ k, k ∈ front i j ++ back i j := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

section
variable {m : ℕ} {G : SimpleGraph (Fin (m + 1))} {b : Fin 3 → Fin m}
  {H : SimpleGraph (Fin 15 ⊕ Fin m)}

/-- A Hamiltonian cycle of `G` gives a Hamiltonian path of `H`. -/
private theorem Expansion.path_of_round (h : Expansion G b H) (hm : 2 ≤ m) {g : ℕ → Fin m}
    (hg : Round G g) : ∃ P : List (Fin 15 ⊕ Fin m), P.Nodup ∧ (∀ w, w ∈ P) ∧ P.IsChain H.Adj := by
  obtain ⟨hi, h0, h1, ha⟩ := hg
  obtain ⟨i, hbi⟩ := (h.nbr _).mp h0
  obtain ⟨j, hbj⟩ := (h.nbr _).mp h1
  have hij : i ≠ j := by
    rintro rfl
    have := hi 0 (by omega) (m - 1) (by omega) (hbi.symm.trans hbj)
    omega
  obtain ⟨c1, e1⟩ := front_back.1 i j hij
  obtain ⟨c2, e2⟩ := front_back.2.1 i j hij
  obtain ⟨hn, hc⟩ := front_back.2.2 i j hij
  have hK {l : List (Fin 15)} (hl : l.IsChain Link) : (l.map .inl).IsChain H.Adj :=
    (List.isChain_map _).mpr (hl.imp fun k l => (h.new k l).mpr)
  have hs : Function.Surjective fun i : Fin m => g i :=
    Finite.injective_iff_surjective.mp fun i j e => Fin.ext (hi i i.2 j j.2 e)
  have hm : m ≠ 0 := by omega
  let M : List (Fin 15 ⊕ Fin m) := (List.range m).map fun i => .inr (g i)
  have hM : M.IsChain H.Adj := (List.isChain_map _).mpr
    ((List.isChain_range _ _).mpr fun i hi => (h.old _ _).mpr (ha i (by omega)))
  refine ⟨(front i j).map .inl ++ (M ++ (back i j).map .inl), ?_, ?_, List.isChain_append.mpr
    ⟨hK c1, List.isChain_append.mpr ⟨hM, hK c2, ?_⟩, ?_⟩⟩
  · rw [List.nodup_append] at hn
    simp only [List.nodup_append, List.nodup_map_iff Sum.inl_injective, hn.1, hn.2.1, true_and, M]
    refine ⟨⟨(List.nodup_map_iff_inj_on List.nodup_range).mpr fun i h j h' e => ?_, by simp⟩, ?_⟩
    · exact hi i (by simpa using h) j (by simpa using h') (Sum.inr_injective e)
    · simpa using hn.2.2
  · rintro (k | u)
    · simpa [M] using hc k
    · obtain ⟨i, rfl⟩ := hs u
      simpa [M] using ⟨_, i.2, rfl⟩
  · simpa [M, e2, List.getLast?_range, hm] using ((h.leg _ _).mpr ⟨j, rfl, hbj⟩).symm
  · simpa [M, e1, List.head?_range, hm] using (h.leg _ _).mpr ⟨i, rfl, hbi⟩

/-- The first place after `i` where `p` becomes true, if `p` fails at `i` and holds at `j`. -/
private theorem first {p : ℕ → Prop} {i j : ℕ} (h : i ≤ j) (hi : ¬p i) (hj : p j) :
    ∃ k, i ≤ k ∧ k < j ∧ p (k + 1) ∧ ∀ r, i ≤ r → r ≤ k → ¬p r := by
  classical
  have hex : ∃ k, i ≤ k ∧ p k := ⟨j, h, hj⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have h3 := Nat.find_min' hex ⟨h, hj⟩
  have h4 : Nat.find hex ≠ i := fun e => hi (e ▸ h2)
  refine ⟨Nat.find hex - 1, by omega, by omega, by rwa [Nat.sub_add_cancel (by omega)],
    fun r hr hr' hp => Nat.find_min hex (show r < _ by omega) ⟨hr, hp⟩⟩

/-- A Hamiltonian path of `H` gives a Hamiltonian cycle of `G`. -/
private theorem Expansion.round_of_path (h : Expansion G b H) (hm : 2 ≤ m)
    {P : List (Fin 15 ⊕ Fin m)} (hd : P.Nodup) (hP : ∀ w, w ∈ P) (hc : P.IsChain H.Adj) :
    ∃ g, Round G g := by
  obtain ⟨f, N, hi, hs, ha⟩ : ∃ (f : ℕ → Fin 15 ⊕ Fin m) (N : ℕ),
      (∀ {i j}, i < N → j < N → f i = f j → i = j) ∧ (∀ w, ∃ i < N, f i = w) ∧
        ∀ {i}, i + 1 < N → H.Adj (f i) (f (i + 1)) := by
    let f (i : ℕ) := P.getD i (.inl 0)
    have hf {i} (h : i < P.length) : f i = P[i] := List.getD_eq_getElem _ _ h
    refine ⟨f, P.length, fun {i j} hi hj e => ?_, fun w => ?_, fun {i} hi => ?_⟩
    · rw [hf hi, hf hj] at e
      exact hd.getElem_inj_iff.mp e
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hP w)
      exact ⟨i, hi, hf hi⟩
    · rw [hf (by omega), hf hi]
      exact List.isChain_iff_getElem.mp hc i hi
  -- a set `B` of vertices with a single gate `z` contains an end of the path
  have ends (B : Fin 15 → Prop) (z p : Fin 15) (hp : B p) (hz : ∀ j, ¬B (port j))
      (hB : ∀ k l, Link k l → B k → ¬B l → l = z) :
      (∃ k, f 0 = .inl k ∧ B k) ∨ ∃ k, f (N - 1) = .inl k ∧ B k := by
    let C (w : Fin 15 ⊕ Fin m) := ∃ k, w = .inl k ∧ B k
    have gate {w w'} (ha : H.Adj w w') (hw : C w) (hw' : ¬C w') : w' = .inl z := by
      obtain ⟨k, rfl, hk⟩ := hw
      rcases w' with l | u
      · exact congrArg _ (hB k l ((h.new k l).mp ha) hk fun hl => hw' ⟨l, rfl, hl⟩)
      · obtain ⟨j, rfl, -⟩ := (h.leg k u).mp ha
        exact (hz j hk).elim
    by_contra! hn
    obtain ⟨r, hr, e⟩ := hs (.inl p)
    have hC : C (f r) := ⟨p, e, hp⟩
    obtain ⟨k, -, hk, h1, h2⟩ := first (p := fun r => C (f r)) r.zero_le
      (fun ⟨k, e, hk⟩ => hn.1 k e hk) hC
    obtain ⟨l, hl, hl', h3, h4⟩ := first (p := fun r => ¬C (f r)) (show r ≤ N - 1 by omega)
      (not_not.mpr hC) fun ⟨k, e, hk⟩ => hn.2 k e hk
    have := hi (by omega) (by omega) ((gate (ha (by omega)).symm h1 (h2 k k.zero_le le_rfl)).trans
      (gate (ha (by omega)) (not_not.mp (h4 l hl le_rfl)) h3).symm)
    omega
  -- the two dead ends contain the two ends of the path
  obtain ⟨⟨k, h0⟩, ⟨l, h1⟩⟩ : (∃ k, f 0 = .inl k) ∧ ∃ k, f (N - 1) = .inl k := by
    rcases ends (fun k => 5 ≤ k ∧ k < 10) 0 5 (by decide) (by decide) (by decide) with
      ⟨k, hk, h1⟩ | ⟨k, hk, h1⟩ <;>
    rcases ends (fun k => 10 ≤ k) 4 10 (by decide) (by decide) (by decide) with
      ⟨l, hl, h2⟩ | ⟨l, hl, h2⟩
    · cases hk.symm.trans hl
      exact (h1.2.not_ge h2).elim
    · exact ⟨⟨k, hk⟩, l, hl⟩
    · exact ⟨⟨l, hl⟩, k, hk⟩
    · cases hk.symm.trans hl
      exact (h1.2.not_ge h2).elim
  -- the path enters and leaves the old vertices only once, as it uses no edge twice
  let S r := ∃ u, f r = .inr u
  have h0 : ¬S 0 := fun ⟨u, e⟩ => by cases h0.symm.trans e
  have h1 : ¬S (N - 1) := fun ⟨u, e⟩ => by cases h1.symm.trans e
  have enter {r} (hr : r + 1 < N) (h2 : ¬S r) (h3 : S (r + 1)) :
      ∃ j, f r = .inl (port j) ∧ f (r + 1) = .inr (b j) := by
    obtain ⟨u, e⟩ := h3
    have := ha hr
    cases e' : f r with
    | inr u => exact (h2 ⟨u, e'⟩).elim
    | inl k =>
      rw [e, e', h.leg] at this
      obtain ⟨j, rfl, rfl⟩ := this
      exact ⟨j, rfl, e⟩
  have leave {r} (hr : r + 1 < N) (h2 : S r) (h3 : ¬S (r + 1)) :
      ∃ j, f r = .inr (b j) ∧ f (r + 1) = .inl (port j) := by
    obtain ⟨u, e⟩ := h2
    have := (ha hr).symm
    cases e' : f (r + 1) with
    | inr u => exact (h3 ⟨u, e'⟩).elim
    | inl k =>
      rw [e, e', h.leg] at this
      obtain ⟨j, rfl, rfl⟩ := this
      exact ⟨j, e, rfl⟩
  obtain ⟨r, hr, e⟩ := hs (.inr ⟨0, by omega⟩)
  obtain ⟨k, -, hk, h2, h3⟩ := first r.zero_le h0 ⟨_, e⟩
  obtain ⟨l, hl, hl', h4, h5⟩ := first (p := fun r => ¬S r) (show k + 1 ≤ N - 1 by omega)
    (not_not.mpr h2) h1
  obtain ⟨i₁, a₁, b₁⟩ := enter (by omega) (h3 k k.zero_le le_rfl) h2
  obtain ⟨i₂, a₂, b₂⟩ := leave (by omega) (not_not.mp (h5 l hl le_rfl)) h4
  have hout {t} (ht : l < t) (htN : t < N) : ¬S t := fun hS => by
    obtain ⟨q, hq, hq', h6, h7⟩ := first (show l + 1 ≤ t by omega) h4 hS
    obtain ⟨p, hp, hp', h8, h9⟩ := first (p := fun r => ¬S r) (show q + 1 ≤ N - 1 by omega)
      (not_not.mpr h6) h1
    obtain ⟨i₃, a₃, b₃⟩ := enter (by omega) (h7 q hq le_rfl) h6
    obtain ⟨i₄, a₄, b₄⟩ := leave (by omega) (not_not.mp (h9 p hp le_rfl)) h8
    have key : ∀ i j k l : Fin 3, i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l := by decide
    rcases key i₁ i₂ i₃ i₄ with rfl | rfl | rfl | rfl | rfl | rfl
    · have := hi (by omega) (by omega) (a₁.trans b₂.symm); omega
    · have := hi (by omega) (by omega) (a₁.trans a₃.symm); omega
    · have := hi (by omega) (by omega) (a₁.trans b₄.symm); omega
    · have := hi (by omega) (by omega) (a₂.trans b₃.symm); omega
    · have := hi (by omega) (by omega) (a₂.trans a₄.symm); omega
    · have := hi (by omega) (by omega) (a₃.trans b₄.symm); omega
  -- so the old vertices are the entries `k + 1, …, l`
  have hg (i) : ∃ u, i < l - k → f (k + 1 + i) = .inr u := by
    by_cases hi : i < l - k
    · obtain ⟨u, hu⟩ := not_not.mp (h5 (k + 1 + i) (by omega) (by omega))
      exact ⟨u, fun _ => hu⟩
    · exact ⟨⟨0, by omega⟩, fun h => (hi h).elim⟩
  choose g hg using hg
  have hgi (i) (h6 : i < l - k) (j) (h7 : j < l - k) (e : g i = g j) : i = j := by
    have := hi (by omega) (by omega) ((hg i h6).trans ((congrArg _ e).trans (hg j h7).symm))
    omega
  have hm : l - k = m := by
    have : Function.Bijective fun i : Fin (l - k) => g i := by
      refine ⟨fun i j e => Fin.ext (hgi i i.2 j j.2 e), fun u => ?_⟩
      obtain ⟨t, ht, e⟩ := hs (.inr u)
      have h6 : k < t := not_le.mp fun h => h3 t t.zero_le h ⟨u, e⟩
      have h7 : t ≤ l := not_lt.mp fun h => hout h ht ⟨u, e⟩
      refine ⟨⟨t - (k + 1), by omega⟩, Sum.inr_injective ((hg _ (by simp; omega)).symm.trans ?_)⟩
      rw [← e, show k + 1 + (t - (k + 1)) = t by omega]
    simpa using Fintype.card_of_bijective this
  subst hm
  refine ⟨g, hgi, ?_, ?_, fun i h2 => ?_⟩
  · exact (h.nbr _).mpr ⟨i₁, Sum.inr_injective (b₁.symm.trans (hg 0 (by omega)))⟩
  · refine (h.nbr _).mpr ⟨i₂, Sum.inr_injective (a₂.symm.trans ?_)⟩
    rw [← hg _ (by omega), show k + 1 + (l - k - 1) = l by omega]
  · have := ha (i := k + 1 + i) (by omega)
    rwa [hg i (by omega), show k + 1 + i + 1 = k + 1 + (i + 1) by omega, hg _ h2, h.old] at this

end

/-! ### Planarity -/

/-- The edges of the gadget in both directions. -/
private def darts : List (ℕ × ℕ) := net ++ net.map Prod.swap

/-- Twelve arrangements of the gadget. The digits of the two numbers, from right to left, are the
places of the vertices `0, …, 4` in the horizontal order and in the order of height. -/
private def spots : List (ℕ × ℕ) :=
  [(32410, 32140), (23014, 32140), (42301, 13204), (32041, 23104), (23104, 32401), (32140, 32401),
    (42031, 13024), (32401, 23014), (32410, 32041), (12403, 12043), (21034, 31420), (34210, 31420)]

/-- The vertex among `0, …, 4` to which the dead end with the vertex `k` is attached. -/
private def root (k : ℕ) : ℕ := if k < 5 then k else (k - 5) / 5 * 4

/-- The horizontal ranks for the arrangement `t`. A dead end is directly to the right of its
root. -/
private def px (t : ℕ × ℕ) (k : ℕ) : ℕ :=
  6 * (t.1 / 10 ^ root k % 10) + if k < 5 then 0 else k % 5 + 1

/-- The ranks of height for the arrangement `t`. A dead end is directly below its root. -/
private def py (t : ℕ × ℕ) (k : ℕ) : ℕ :=
  6 * (t.2 / 10 ^ root k % 10) + if k < 5 then 5 else (k + 1) % 5

private theorem ranks : ∀ t ∈ spots,
    (∀ k l : Fin 15, (px t k = px t l → k = l) ∧ (py t k = py t l → k = l)) ∧
      ∀ k : Fin 15, px t k < 30 ∧ py t k < 30 := by
  decide +kernel

/-- The condition of `SimpleGraph.VisibleOrder` for two edges `e` and `e'` of the gadget. -/
private def inner (t e e' : ℕ × ℕ) : Bool :=
  px t e'.1 ≤ px t e.1 || px t e.2 ≤ px t e'.1 || max (py t e.1) (py t e.2) ≤ py t e'.1 ||
    py t e'.2 ≤ max (py t e.1) (py t e.2)

private theorem inner_all : spots.all fun t => darts.all fun e => darts.all (inner t e) := by
  decide +kernel

/-! The next three conditions are about the edge that leaves the gadget at port `i` and the edges of
the gadget. The other end of the first edge is higher than the gadget (`up`), or it is lower and to
the right (`right`), or lower and to the left (`left`). -/

private def up (t : ℕ × ℕ) (i : ℕ) : Bool := darts.all fun e =>
  px t i ≤ px t e.1 || px t e.2 ≤ px t i || max (py t e.1) (py t e.2) ≤ py t i

private def right (t : ℕ × ℕ) (i : ℕ) : Bool := darts.all fun e =>
  px t e.1 ≤ px t i || py t i ≤ py t e.1 || py t e.2 ≤ py t i

private def left (t : ℕ × ℕ) (i : ℕ) : Bool := darts.all fun e =>
  px t i ≤ px t e.1 || py t i ≤ py t e.1 || py t e.2 ≤ py t i

/-- The conditions for the two edges that leave the gadget at the ports `i` and `j`. Here `σ` and
`τ` give the places of four vertices of `G` in the horizontal order and in the order of height:
index `0` stands for the vertex `0`, and index `j + 1` for its neighbour at port `j`. -/
private def outer (σ τ : Fin 4 → Fin 4) (t : ℕ × ℕ) (i j : Fin 3) : Bool :=
  (τ 0 < τ i.succ && τ j.succ ≤ τ i.succ ||
    τ i.succ < τ 0 && (τ j.succ < τ 0 || py t i ≤ py t j) ||
    σ 0 < σ i.succ && px t j ≤ px t i ||
    σ i.succ < σ 0 && px t i ≤ px t j) &&
  (τ 0 < τ i.succ || τ 0 < τ j.succ || py t j ≤ py t i ||
    (σ j.succ ≤ σ 0 || σ i.succ ≤ σ j.succ) && (σ j.succ ≤ σ i.succ || σ 0 ≤ σ j.succ))

/-- For all orders of the vertex `0` of `G` and its neighbours, one of the twelve arrangements
satisfies all conditions. -/
private theorem exists_spot : ∀ σ τ : Equiv.Perm (Fin 4), spots.any fun t =>
    (List.finRange 3).all fun i =>
      (if τ 0 < τ i.succ then up t i
        else if σ 0 < σ i.succ then right t i else left t i) &&
      (List.finRange 3).all (outer σ τ t i) := by
  decide +kernel

/-- Four different numbers are in the same order as a permutation of `0, 1, 2, 3`. -/
private theorem exists_perm (z : Fin 4 → ℕ) (hz : z.Injective) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i j, σ i ≤ σ j ↔ z i ≤ z j := by
  have h : StrictMono (z ∘ Tuple.sort z) :=
    (Tuple.monotone_sort z).strictMono_of_injective (hz.comp (Tuple.sort z).injective)
  exact ⟨(Tuple.sort z)⁻¹, fun i j => by simpa using
    (h.le_iff_le (a := (Tuple.sort z)⁻¹ i) (b := (Tuple.sort z)⁻¹ j)).symm⟩

section
variable {m : ℕ} {G : SimpleGraph (Fin (m + 1))} {b : Fin 3 → Fin m}
  {H : SimpleGraph (Fin 15 ⊕ Fin m)}

/-- If `G` is drawn by the orders `x` and `y`, then `H` is planar. -/
private theorem Expansion.planar (h : Expansion G b H) {x y : Fin (m + 1) → ℕ}
    (hG : G.VisibleOrder x y) : H.IsPlanar := by
  obtain ⟨hx, hy, hG⟩ := hG
  let v : Fin 4 → Fin (m + 1) := Fin.cons 0 fun j => (b j).succ
  have hv : v.Injective := Fin.cons_injective_iff.mpr
    ⟨fun ⟨j, hj⟩ => Fin.succ_ne_zero _ hj, (Fin.succ_injective m).comp h.inj⟩
  obtain ⟨σ, hσ⟩ := exists_perm (x ∘ v) (hx.comp hv)
  obtain ⟨τ, hτ⟩ := exists_perm (y ∘ v) (hy.comp hv)
  obtain ⟨t, ht, hg⟩ := List.any_eq_true.mp (exists_spot σ τ)
  obtain ⟨hi, hb⟩ := ranks t ht
  have hin := List.all_eq_true.mp inner_all t ht
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, outer, inner,
    Bool.or_eq_true, decide_eq_true_eq, lt_iff_not_ge, hσ, hτ, Function.comp_apply, v,
    Fin.cons_zero, Fin.cons_succ] at hg hin
  simp only [not_le] at hg
  let X : Fin 15 ⊕ Fin m → ℕ := Sum.elim (fun k => 30 * x 0 + px t k) fun u => 30 * x u.succ
  let Y : Fin 15 ⊕ Fin m → ℕ := Sum.elim (fun k => 30 * y 0 + py t k) fun u => 30 * y u.succ
  have h0 (u : Fin m) : x u.succ ≠ x 0 ∧ y u.succ ≠ y 0 :=
    ⟨hx.ne (Fin.succ_ne_zero u), hy.ne (Fin.succ_ne_zero u)⟩
  refine SimpleGraph.VisibleOrder.planar (x := X) (y := Y) ⟨?_, ?_, ?_⟩
  · rintro (k | u) (l | w) e <;> simp only [X, Sum.elim_inl, Sum.elim_inr] at e
    · exact congrArg _ ((hi k l).1 (by omega))
    · have := hb k; have := h0 w; omega
    · have := hb l; have := h0 u; omega
    · exact congrArg _ (Fin.succ_injective _ (hx (by omega)))
  · rintro (k | u) (l | w) e <;> simp only [Y, Sum.elim_inl, Sum.elim_inr] at e
    · exact congrArg _ ((hi k l).2 (by omega))
    · have := hb k; have := h0 w; omega
    · have := hb l; have := h0 u; omega
    · exact congrArg _ (Fin.succ_injective _ (hy (by omega)))
  · have hd {k l : Fin 15} (h : Link k l) : (k.val, l.val) ∈ darts := by
      simpa [darts, or_comm] using h
    have hp (j : Fin 3) : px t j < 30 ∧ py t j < 30 := hb (port j)
    have hG0 (j : Fin 3) : G.Adj 0 (b j).succ := (h.nbr _).mpr ⟨j, rfl⟩
    have hE (i : Fin 3) {k l : Fin 15} (hkl : Link k l) :
        y 0 < y (b i).succ ∧ (px t i ≤ px t k ∨ px t l ≤ px t i ∨
          max (py t k) (py t l) ≤ py t i) ∨
        y (b i).succ < y 0 ∧ (x 0 < x (b i).succ ∧ px t k ≤ px t i ∨
          x (b i).succ < x 0 ∧ px t i ≤ px t k ∨ py t i ≤ py t k ∨ py t l ≤ py t i) := by
      have h1 := (hg i).1
      have := h0 (b i)
      split_ifs at h1 <;> have h1 := List.all_eq_true.mp h1 _ (hd hkl) <;>
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1 <;> omega
    have edge {p q} (hpq : H.Adj p q) : (∃ k l, p = .inl k ∧ q = .inl l ∧ Link k l) ∨
        (∃ i, p = .inl (port i) ∧ q = .inr (b i)) ∨ (∃ i, p = .inr (b i) ∧ q = .inl (port i)) ∨
          ∃ u w, p = .inr u ∧ q = .inr w ∧ G.Adj u.succ w.succ := by
      rcases p with k | u <;> rcases q with l | w
      · exact .inl ⟨k, l, rfl, rfl, (h.new k l).mp hpq⟩
      · obtain ⟨i, rfl, rfl⟩ := (h.leg k w).mp hpq
        exact .inr (.inl ⟨i, rfl, rfl⟩)
      · obtain ⟨i, rfl, rfl⟩ := (h.leg l u).mp hpq.symm
        exact .inr (.inr (.inl ⟨i, rfl, rfl⟩))
      · exact .inr (.inr (.inr ⟨u, w, rfl, rfl, (h.old u w).mp hpq⟩))
    intro p q r s hpq hrs h1 h2 h3
    rcases edge hpq with ⟨k, l, rfl, rfl, e⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ |
        ⟨u, w, rfl, rfl, e⟩ <;>
      rcases edge hrs with ⟨k', l', rfl, rfl, e'⟩ | ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ |
        ⟨u', w', rfl, rfl, e'⟩ <;>
      simp only [X, Y, port, Sum.elim_inl, Sum.elim_inr] at h1 h2 h3 ⊢
    · have := hin _ (hd e) _ (hd e'); dsimp only at this; omega
    · have := hE j e; omega
    · have := hb l; omega
    · have := hb l; omega
    · have := hE i e'; have := hb l'; omega
    · have := (hg i).2 j; have := hp j; have := h0 (b j); omega
    · have := (hg i).2 j; have := hp i; have := hp j; have := h0 (b i); have := h0 (b j); omega
    · have := hp i; have := h0 u'
      have := hG (hG0 i) e' (by omega) (by omega) (by omega); omega
    · have := hE i e'; have := hb k'; have := hb l'; omega
    · have := (hg i).2 j; have := hp j; have := h0 (b j); omega
    · have := (hg i).2 j; have := hp i; have := hp j; have := h0 (b i); have := h0 (b j); omega
    · have := hp i; have := h0 u'
      have := hG (hG0 i).symm e' (by omega) (by omega) (by omega); omega
    · have := hb k'; have := hb l'; have := h0 u; have := h0 w; omega
    · have := hp j; have := h0 u; have := h0 w
      have := hG e (hG0 j) (by omega) (by omega) (by omega); omega
    · have := hp j; have := h0 u; have := h0 w
      have := hG e (hG0 j).symm (by omega) (by omega) (by omega); omega
    · have := hG e e' (by omega) (by omega) (by omega); omega

end

/-! ### Degrees -/

open Classical in
/-- If `G` is cubic, then so is `H`. -/
private theorem Expansion.cubic {m : ℕ} {G : SimpleGraph (Fin (m + 1))} {b : Fin 3 → Fin m}
    {H : SimpleGraph (Fin 15 ⊕ Fin m)} (h : Expansion G b H) (hG : G.IsRegularOfDegree 3) :
    H.IsRegularOfDegree 3 := by
  rintro (k | u)
  · have hc : ∀ k : Fin 15, (Finset.univ.filter (Link k)).card = if k.val < 3 then 2 else 3 := by
      decide
    have : H.neighborFinset (.inl k) = (Finset.univ.filter (Link k)).disjSum
        (Finset.univ.filter fun u => ∃ j, k = port j ∧ b j = u) := by
      ext (l | u) <;> simp [h.new, h.leg]
    rw [← H.card_neighborFinset_eq_degree, this, Finset.card_disjSum, hc]
    split
    · rename_i hk
      have : (Finset.univ.filter fun u => ∃ j, k = port j ∧ b j = u) = {b ⟨k, hk⟩} := by
        ext u
        simp only [Finset.mem_filter_univ, Finset.mem_singleton]
        exact ⟨fun ⟨j, hj, e⟩ => by subst hj; exact e.symm, fun e => ⟨⟨k, hk⟩, rfl, e.symm⟩⟩
      rw [this, Finset.card_singleton]
    · rename_i hk
      have : (Finset.univ.filter fun u => ∃ j, k = port j ∧ b j = u) = ∅ := by
        simp only [Finset.filter_eq_empty_iff]
        rintro u - ⟨j, rfl, -⟩
        exact hk j.2
      rw [this, Finset.card_empty]
  · rw [← hG u.succ, ← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => Sum.elim (fun _ => 0) Fin.succ w) ?_ ?_ ?_
    · rintro (k | w) hw <;> rw [H.mem_neighborFinset] at hw <;> rw [G.mem_neighborFinset]
      · obtain ⟨j, -, hj⟩ := (h.leg _ _).mp hw.symm
        exact ((h.nbr _).mpr ⟨j, hj⟩).symm
      · exact (h.old _ _).mp hw
    · rintro (k | w) hw (l | w') hw' e <;> simp only [H.mem_neighborFinset] at hw hw'
      · obtain ⟨j, rfl, hj⟩ := (h.leg _ _).mp hw.symm
        obtain ⟨j', rfl, hj'⟩ := (h.leg _ _).mp hw'.symm
        rw [h.inj (hj.trans hj'.symm)]
      · exact (Fin.succ_ne_zero _ e.symm).elim
      · exact (Fin.succ_ne_zero _ e).elim
      · exact congrArg _ (Fin.succ_injective _ e)
    · intro w hw
      rw [G.mem_neighborFinset] at hw
      cases w using Fin.cases with
      | zero =>
        obtain ⟨j, hj⟩ := (h.nbr _).mp hw.symm
        exact ⟨.inl (port j), by simpa using ((h.leg _ _).mpr ⟨j, rfl, hj⟩).symm, rfl⟩
      | succ w => exact ⟨.inr w, by simpa using (h.old _ _).mpr hw, rfl⟩

/-! ### The new instance -/

/-- The other end of an edge at the vertex `0`. -/
private def other (e : ℕ × ℕ) : List ℕ := if e.1 = 0 then [e.2] else if e.2 = 0 then [e.1] else []

/-- The new instance. The gadget has the vertices `0, …, 14`, and an old vertex `u ≥ 1` becomes
`u + 14`. The other ends of the edges at `0` are joined to the ports in the order of the list. -/
private def expand (i : ℕ × List (ℕ × ℕ)) : ℕ × List (ℕ × ℕ) :=
  (i.1 + 14, net ++ (i.2.flatMap other).zipIdx.map (fun p => (p.2, p.1 + 14)) ++
    (i.2.filter fun e => decide (0 < e.1) && decide (0 < e.2)).map fun e => (e.1 + 14, e.2 + 14))

private theorem poly_expand : PolyRaw expand := by
  unfold expand other
  fun_prop

private theorem mem_net : ∀ e ∈ net, e.1 < e.2 ∧ e.2 < 15 := by decide

section
variable {m : ℕ} {E : List (ℕ × ℕ)}

private theorem mem_expand {x y : ℕ} : (x, y) ∈ (expand (m + 1, E)).2 ↔ (x, y) ∈ net ∨
    (∃ u, (E.flatMap other)[x]? = some u ∧ y = u + 14) ∨
      ∃ a c, (a, c) ∈ E ∧ 0 < a ∧ 0 < c ∧ x = a + 14 ∧ y = c + 14 := by
  simp only [expand, List.append_assoc, List.mem_append, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Prod.exists, Prod.mk.injEq,
    List.mem_zipIdx_iff_getElem?]
  grind

private theorem mem_others {u : ℕ} (hw : WellFormed (m + 1, E)) : u ∈ E.flatMap other ↔
    ((0, u) ∈ E ∨ (u, 0) ∈ E) := by
  simp only [List.mem_flatMap, other, Prod.exists]
  constructor
  · rintro ⟨a, c, he, hu⟩
    grind
  · rintro (h | h)
    · exact ⟨0, u, h, by simp⟩
    · have := (hw.2.2 _ h).2.2.1
      exact ⟨u, 0, h, by simp_all⟩

private theorem nodup_others (hw : WellFormed (m + 1, E)) : (E.flatMap other).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun e he => ?_, ?_⟩
  · unfold other; split_ifs <;> simp
  · refine hw.2.1.imp_of_mem fun {e e'} he he' hne u hu hu' => ?_
    have h1 := hw.2.2 e he
    have h2 := hw.2.2 e' he'
    obtain ⟨a, c⟩ := e
    obtain ⟨a', c'⟩ := e'
    simp only [other] at hu hu' h1 h2
    grind

private theorem adj_iff {i : ℕ × List (ℕ × ℕ)} {u w : Fin i.1} :
    (Graph i).Adj u w ↔ u ≠ w ∧ ((u.val, w.val) ∈ i.2 ∨ (w.val, u.val) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

open Classical in
private theorem length_others (hw : WellFormed (m + 1, E))
    (hG : (Graph (m + 1, E)).IsRegularOfDegree 3) : (E.flatMap other).length = 3 := by
  rw [← hG (0 : Fin (m + 1)), ← SimpleGraph.card_neighborFinset_eq_degree,
    ← List.toFinset_card_of_nodup (nodup_others hw), ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext u
  simp only [List.mem_toFinset, mem_others hw, Finset.mem_map, SimpleGraph.mem_neighborFinset]
  constructor
  · intro h
    have hu : u < m + 1 ∧ u ≠ 0 := by
      rcases h with h | h
      · exact ⟨(hw.2.2 _ h).2.1, (hw.2.2 _ h).2.2.1.symm⟩
      · exact ⟨(hw.2.2 _ h).1, (hw.2.2 _ h).2.2.1⟩
    exact ⟨⟨u, hu.1⟩, adj_iff.mpr ⟨by simpa [Fin.ext_iff] using hu.2.symm, h⟩, rfl⟩
  · rintro ⟨u, h, rfl⟩
    exact (adj_iff.mp h).2

/-- The numbers of the vertices in the new instance. -/
private def place (m : ℕ) (E : List (ℕ × ℕ)) : Fin 15 ⊕ Fin m ≃ Fin (expand (m + 1, E)).1 :=
  finSumFinEquiv.trans (finCongr (by simp only [expand]; omega))

private theorem place_inl (k : Fin 15) : (place m E (.inl k)).val = k := by simp [place]

private theorem place_inr (u : Fin m) : (place m E (.inr u)).val = u + 1 + 14 := by
  simp [place]; omega

/-- The graph of the new instance on the vertices of the gadget and the old vertices except `0`. -/
private abbrev Expanded (m : ℕ) (E : List (ℕ × ℕ)) : SimpleGraph (Fin 15 ⊕ Fin m) :=
  (HamiltonianPathUndirected.Graph (expand (m + 1, E))).comap (place m E)

private theorem expanded_adj {p q : Fin 15 ⊕ Fin m} : (Expanded m E).Adj p q ↔ p ≠ q ∧
    (((place m E p).val, (place m E q).val) ∈ (expand (m + 1, E)).2 ∨
      ((place m E q).val, (place m E p).val) ∈ (expand (m + 1, E)).2) := by
  rw [← (place m E).injective.ne_iff]
  exact adj_iff

open Classical in
/-- The new instance is well formed, and its graph arises from the old one by putting the gadget in
place of the vertex `0`. -/
private theorem exists_expansion (hw : WellFormed (m + 1, E))
    (hG : (Graph (m + 1, E)).IsRegularOfDegree 3) :
    WellFormed (expand (m + 1, E)) ∧ ∃ b, Expansion (Graph (m + 1, E)) b (Expanded m E) := by
  have hl := length_others hw hG
  have hE {u} : u ∈ E.flatMap other ↔ (0, u) ∈ E ∨ (u, 0) ∈ E := mem_others hw
  have hr {u w} (h : (u, w) ∈ E) : u < m + 1 ∧ w < m + 1 ∧ u ≠ w := by
    have := hw.2.2 _ h
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  have hb (j : Fin 3) : ∃ u : Fin m, (E.flatMap other)[j.val]? = some (u.val + 1) := by
    have hj : j.val < (E.flatMap other).length := by rw [hl]; exact j.2
    have : (E.flatMap other)[j.val] < m + 1 ∧ (E.flatMap other)[j.val] ≠ 0 := by
      rcases hE.mp (List.getElem_mem hj) with h | h
      · exact ⟨(hr h).2.1, (hr h).2.2.symm⟩
      · exact ⟨(hr h).1, (hr h).2.2⟩
    refine ⟨⟨(E.flatMap other)[j.val] - 1, by omega⟩, ?_⟩
    rw [List.getElem?_eq_getElem hj, Nat.sub_add_cancel (by omega)]
  choose b hb using hb
  have hL {x u : ℕ} : (E.flatMap other)[x]? = some u ↔ ∃ j : Fin 3, x = j ∧ u = b j + 1 := by
    constructor
    · intro h
      obtain ⟨hx, -⟩ := List.getElem?_eq_some_iff.mp h
      rw [hl] at hx
      exact ⟨⟨x, hx⟩, rfl, by simpa using h.symm.trans (hb ⟨x, hx⟩)⟩
    · rintro ⟨j, rfl, rfl⟩
      exact hb j
  have hM {x y : ℕ} : (x, y) ∈ (expand (m + 1, E)).2 ↔ (x, y) ∈ net ∨
      (∃ j : Fin 3, x = j ∧ y = b j + 1 + 14) ∨
        ∃ a c, (a, c) ∈ E ∧ 0 < a ∧ 0 < c ∧ x = a + 14 ∧ y = c + 14 := by
    rw [mem_expand]
    simp only [hL]
    grind
  have hn {x y} (h : (x, y) ∈ net) : x < y ∧ y < 15 := mem_net _ h
  have hi : b.Injective := fun j j' h => Fin.ext (((nodup_others hw).getElem?_inj
    (by rw [hl]; exact j.2)).mp (by rw [hb, hb, h]))
  have hm : 3 ≤ m := by simpa using Fintype.card_le_of_injective b hi
  refine ⟨⟨Nat.succ_pos _, ?_, ?_⟩, b, hi, ?_, ?_, ?_, ?_⟩
  · have h1 : (E.flatMap other).zipIdx.Nodup :=
      .of_map Prod.fst (by rw [List.zipIdx_map_fst]; exact nodup_others hw)
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨by decide, h1.map fun p q h => ?_, ?_⟩,
      (hw.2.1.filter _).map fun p q h => ?_, ?_⟩
    · simpa [Prod.ext_iff, and_comm] using h
    · rintro ⟨x, y⟩ h ⟨x', y'⟩ h'
      have := hn h
      simp only [List.mem_map, List.mem_zipIdx_iff_getElem?, Prod.exists, hL] at h'
      grind
    · simpa [Prod.ext_iff] using h
    · rintro ⟨x, y⟩ h ⟨x', y'⟩ h'
      simp only [List.mem_append, List.mem_map, List.mem_zipIdx_iff_getElem?, Prod.exists, hL] at h
      simp only [List.mem_map, List.mem_filter, Prod.exists] at h'
      grind
  · rintro ⟨x, y⟩ h
    rw [hM] at h
    change x < m + 1 + 14 ∧ y < m + 1 + 14 ∧ x ≠ y ∧ (y, x) ∉ (expand (m + 1, E)).2
    have h2 {a c} (h : (a, c) ∈ E) : (c, a) ∉ E := (hw.2.2 _ h).2.2.2
    rw [hM]
    grind
  · intro u
    have : u.val + 1 ∈ E.flatMap other ↔ ∃ j, b j = u := by
      rw [List.mem_iff_getElem?]
      simp only [hL, Fin.ext_iff]
      grind
    rw [adj_iff, ← this, hE]
    simp [Fin.ext_iff]
  · intro k l
    rw [expanded_adj, place_inl, place_inl, hM, hM]
    simp only [Link]
    grind
  · intro k u
    rw [expanded_adj, place_inl, place_inr, hM, hM]
    simp only [port]
    grind
  · intro u w
    rw [expanded_adj, place_inr, place_inr, hM, hM, adj_iff]
    simp only
    grind

end

/-- A Hamiltonian path of an instance, with other names for the vertices. -/
private theorem feasible_iff {i : ℕ × List (ℕ × ℕ)} {α : Type} (e : α ≃ Fin i.1) :
    HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible i ↔
      ∃ P : List α, P.Nodup ∧ (∀ w, w ∈ P) ∧
        P.IsChain ((HamiltonianPathUndirected.Graph i).comap e).Adj := by
  constructor
  · rintro ⟨P, h1, -, h2, h3⟩
    refine ⟨P.map e.symm, h1.map e.symm.injective, fun w => ?_, (List.isChain_map _).mpr ?_⟩
    · exact List.mem_map.mpr ⟨e w, h2 _, e.symm_apply_apply w⟩
    · simpa [List.isChain_iff_getElem] using h3
  · rintro ⟨P, h1, h2, h3⟩
    have h : ∀ v, v ∈ P.map e := fun v => List.mem_map.mpr ⟨e.symm v, h2 _, e.apply_symm_apply v⟩
    refine ⟨P.map e, h1.map e.injective, ?_, h, ?_⟩
    · rw [← List.toFinset_card_of_nodup (h1.map e.injective),
        Finset.eq_univ_of_forall fun v => List.mem_toFinset.mpr (h v), Finset.card_univ,
        Fintype.card_fin]
    · exact List.isChain_iff_getElem.mp ((List.isChain_map _).mpr h3)

open Classical in
/-- On cubic planar graphs, HAMILTONIAN PATH for the new instance is HAMILTONIAN CIRCUIT for the old
one. -/
private theorem expand_correct {i : ℕ × List (ℕ × ℕ)} (hw : WellFormed i)
    (hG : (Graph i).IsRegularOfDegree 3) (hp : (Graph i).IsPlanar) :
    CubicPlanarWellFormed (expand i) ∧
      (HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible (expand i) ↔
        HamiltonianCycleUndirectedFeasible i) := by
  obtain ⟨_ | m, E⟩ := i
  · exact (lt_irrefl _ hw.1).elim
  obtain ⟨hw', b, h⟩ := exists_expansion hw hG
  have hm : 3 ≤ m := by simpa using Fintype.card_le_of_injective b h.inj
  obtain ⟨x, y, hxy, -⟩ := SimpleGraph.VisibleOrder.of_planar hG hp
  let e := SimpleGraph.Iso.comap (place m E) (HamiltonianPathUndirected.Graph (expand (m + 1, E)))
  refine ⟨⟨hw', fun v => ?_, ?_⟩, ?_⟩
  · rw [← h.cubic hG (e.symm v)]
    exact (e.symm.degree_eq v).symm
  · exact FiveColor.planar_of_injective_hom (h.planar hxy) e.symm.toHom e.symm.injective
  · rw [feasible_iff (place m E), HamiltonianCycleUndirectedFeasible,
      isHamiltonian_iff_round (by omega : 2 ≤ m)]
    constructor
    · rintro ⟨P, h1, h2, h3⟩
      exact ⟨by simp only; omega, h.round_of_path (by omega) h1 h2 h3⟩
    · rintro ⟨-, g, hg⟩
      exact h.path_of_round (by omega) hg

/-- **SAT reduces to HAMILTONIAN PATH on cubic planar graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT39], comment; Garey, Johnson
and Tarjan (1976); ISGCI (`gc_1102`). -/
public theorem satDec_polyManyOneRed_hamiltonianPathCubicPlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianPathCubicPlanarDec := by
  obtain ⟨F, hF, hFe⟩ := poly_expand
  -- the instance without vertices goes to a list of edges with a vertex out of range
  have h0 : ¬CubicPlanarWellFormed (expand (0, [])) := fun h =>
    lt_irrefl _ (h.1.2.2 (11, 14) (by decide)).2.1
  obtain ⟨f, hf, h⟩ : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
      (hamiltonianPathCubicPlanarDec ∘ F) := by
    refine HamiltonianCircuitCubicPlanarBipartiteBiconnected.satDec_polyManyOneRed_of_agree
      (fun i hw hG hp _ => ?_) (by simp [hamiltonianPathCubicPlanarDec, hFe, h0])
    obtain ⟨h1, h2⟩ := expand_correct hw hG hp
    simp [hamiltonianPathCubicPlanarDec, hFe, h1, h2]
  exact ⟨F ∘ f, hf.comp hF, h⟩

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubicPlanar
