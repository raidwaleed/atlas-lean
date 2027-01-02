/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.Configurations
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.SimpleGraph.Berge.InducedSeqLemmas

/-! # Prisms and odd wheels inside tetrahedron line graphs

Subdivide the edges of `K₄` such that the resulting graph is bipartite. We show that its line graph
contains a long prism or an odd wheel (`HasTetraLine.longPrism_or_oddWheel`). So neither an
impoverished graph nor its complement contains such a line graph, although the definition, which is
that of Chudnovsky and Seymour, does not mention them (`Poor.tetra`). The same holds for the rook
without a corner (`Poor.corner`).

In a subdivision, take a branch with at least two edges. Together with the two ways around it
through the other corners it gives a prism in the line graph. This prism is long unless the branch
has exactly two edges and the four branches that meet it are single edges. Applied to a longest
branch, this leaves only one case, two opposite branches with two edges each. Then the line graph is
a three by three rook without a corner. Six of its cells form an induced cycle, and a seventh one is
the hub of an odd wheel (`HasRookCorner.oddWheel`).

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
  (Sections 4 and 5)][chudnovsky2006strong]
* M. Chudnovsky and P. Seymour, *Even pairs in Berge graphs*, Section 1 (2009; numbering of the
  revision of 27 April 2007)
-/

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

variable {V : Type*} {G : SimpleGraph V}

namespace TetraRoutes

/-- Two distinct vertices whose adjacency is specified by `P`. -/
private def Link (G : SimpleGraph V) (a b : V) (P : Prop) : Prop := a ≠ b ∧ (G.Adj a b ↔ P)

private theorem Link.change {a b : V} {P Q : Prop} (h : Link G a b P) (e : P ↔ Q) :
    Link G a b Q := ⟨h.1, h.2.trans e⟩

private theorem Link.swap {a b : V} {P : Prop} (h : Link G a b P) : Link G b a P :=
  ⟨h.1.symm, (G.adj_comm _ _).trans h.2⟩

/-- A six-cycle with a hub adjacent to the two opposite pairs at positions 1–2 and 4–5. -/
private theorem wheel (c : Fin 6 → V) (z : V)
    (ring : ∀ i j : Fin 6, i < j → Link G (c i) (c j)
      (j.val = i.val + 1 ∨ i.val = 0 ∧ j.val = 5))
    (hub : ∀ i : Fin 6, Link G (c i) z (i.val ≠ 0 ∧ i.val ≠ 3)) : HasOddWheel G := by
  let pos (i : ℕ) : Fin 6 := ⟨i % 6, Nat.mod_lt _ (by decide)⟩
  have atPos {i j : ℕ} (ij : i < j) (j6 : j < 6) :
      Link G (c (pos i)) (c (pos j)) (j = i + 1 ∨ i = 0 ∧ j + 1 = 6) := by
    have hi : (pos i).val = i := Nat.mod_eq_of_lt (ij.trans j6)
    have hj : (pos j).val = j := Nat.mod_eq_of_lt j6
    have lt : pos i < pos j := show (pos i).val < (pos j).val by omega
    exact (ring _ _ lt).change (by omega)
  have hole : InducedHole G (fun i => c (pos i)) 6 :=
    ⟨by decide, fun i => congrArg c (Fin.ext (Nat.add_mod_right i 6)),
      fun _ _ ij j6 => (atPos ij j6).1, fun _ _ ij j6 => (atPos ij j6).2⟩
  have mark (i : ℕ) (hi : i < 6) : CompleteTo G {z} (c (pos i)) ↔ i ≠ 0 ∧ i ≠ 3 := by
    have eq : (pos i).val = i := Nat.mod_eq_of_lt hi
    rw [← show (pos i).val ≠ 0 ∧ (pos i).val ≠ 3 ↔ i ≠ 0 ∧ i ≠ 3 by rw [eq]]
    exact ⟨fun h => (hub _).2.mp (h z rfl).symm, fun h => by
      rintro x rfl
      exact ((hub _).2.mpr h).symm⟩
  have conn : (Gᶜ.induce {z}).Preconnected := fun x y => by rw [Subsingleton.elim x y]
  refine ⟨6, _, {z}, 1, hole, le_rfl, ⟨z, rfl⟩, conn,
    fun i hi => (hub (pos i)).1 hi, odd_one, by decide, ?_, ?_, ?_, .inr ⟨4, by decide,
      by decide, (mark 4 (by decide)).mpr (by decide)⟩⟩
  · exact fun h => ((mark 0 (by decide)).mp h).1 rfl
  · intro i lo hi
    exact (mark i (by omega)).mpr (by omega)
  · exact fun h => ((mark 3 (by decide)).mp h).2 rfl

private def cell : Fin 6 → Fin 8 := ![6, 0, 2, 5, 4, 7]

private def neighbours (a b : Fin 8) : Prop :=
  a ≠ b ∧ (a.val / 3 = b.val / 3 ∨ a.val % 3 = b.val % 3)

private instance instDecidableNeighbours (a b : Fin 8) : Decidable (neighbours a b) := by
  unfold neighbours
  infer_instance

private theorem rook (h : HasRookCorner G) : HasOddWheel G := by
  obtain ⟨w, adj⟩ := h
  have ring : ∀ i j : Fin 6, i < j → cell i ≠ cell j ∧
      (neighbours (cell i) (cell j) ↔ j.val = i.val + 1 ∨ i.val = 0 ∧ j.val = 5) := by
    decide +kernel
  have hub : ∀ i : Fin 6, cell i ≠ 1 ∧ (neighbours (cell i) 1 ↔ i.val ≠ 0 ∧ i.val ≠ 3) := by
    decide +kernel
  exact wheel (fun i => w (cell i)) (w 1)
    (fun i j ij => ⟨w.injective.ne (ring i j ij).1, (adj _ _).trans (ring i j ij).2⟩)
    (fun i => ⟨w.injective.ne (hub i).1, (adj _ _).trans (hub i).2⟩)

variable {d : Branch → ℕ} {w : Branch → ℕ → V} {a b c f : Fin 4}
  {p q r s t u : ℕ → V} {m n k l j o : ℕ}

/-- The line vertices along one branch, ordered from corner `a` to corner `b`. -/
private structure Leg (G : SimpleGraph V) (d : Branch → ℕ) (w : Branch → ℕ → V)
    (a b : Fin 4) (p : ℕ → V) (m : ℕ) : Prop where
  path : InducedSeq G p m
  edge : ∃ e : Branch, ((e.val.1 = a ∧ e.val.2 = b) ∨ (e.val.1 = b ∧ e.val.2 = a)) ∧
    d e = m + 1 ∧ ∀ i ≤ m, ∃ t < d e, p i = w e t ∧
      ∀ z, Branch.AtCorner d e t z ↔ i = 0 ∧ z = a ∨ i = m ∧ z = b

private theorem forward (h : TetraLine G d w) (e : Branch) :
    Leg G d w e.val.1 e.val.2 (w e) (d e - 1) := by
  obtain ⟨_, col⟩ := h.1
  have pos := (col e).1
  constructor
  · intro i j ij hi
    obtain ⟨eq, adj⟩ := h.2 e i (by omega) e j (by omega)
    refine ⟨fun a => ij.ne (eq.mp a).2, adj.trans ?_⟩
    simp
    omega
  · refine ⟨e, .inl ⟨rfl, rfl⟩, by omega, fun i hi => ⟨i, by omega, rfl, fun z => ?_⟩⟩
    unfold Branch.AtCorner
    rw [show i + 1 = d e ↔ i = d e - 1 by omega]

private theorem Leg.rev (h : Leg G d w a b p m) : Leg G d w b a (fun i => p (m - i)) m := by
  obtain ⟨e, ends, len, pt⟩ := h.edge
  refine ⟨h.path.reverse, e, ends.symm, len, fun i hi => ?_⟩
  obtain ⟨t, lt, eq, pos⟩ := pt (m - i) (Nat.sub_le _ _)
  refine ⟨t, lt, eq, fun z => (pos z).trans ?_⟩
  rw [show m - i = 0 ↔ i = m by omega, show m - i = m ↔ i = 0 by omega, or_comm]

private theorem leg (h : TetraLine G d w) (ab : a ≠ b) : ∃ p m, Leg G d w a b p m := by
  rcases lt_or_gt_of_ne ab with lt | lt
  · exact ⟨_, _, forward h ⟨(a, b), lt⟩⟩
  · exact ⟨_, _, (forward h ⟨(b, a), lt⟩).rev⟩

private theorem Leg.parity (h : Leg G d w a b p m) {side : Fin 4 → Bool}
    (col : ∀ e : Branch, 0 < d e ∧ (Odd (d e) ↔ side e.val.1 ≠ side e.val.2)) :
    Odd (m + 1) ↔ side a ≠ side b := by
  obtain ⟨e, ends, len, _⟩ := h.edge
  rw [← len, (col e).2]
  rcases ends with ⟨x, y⟩ | ⟨x, y⟩
  · rw [x, y]
  · rw [x, y, ne_comm]

private theorem Leg.cross (P : Leg G d w a b p m) (h : TetraLine G d w)
    (Q : Leg G d w c f q n) (diff : ¬(a = c ∧ b = f ∨ a = f ∧ b = c))
    {i j : ℕ} (hi : i ≤ m) (hj : j ≤ n) : Link G (p i) (q j)
      (i = 0 ∧ j = 0 ∧ a = c ∨ i = 0 ∧ j = n ∧ a = f ∨
        i = m ∧ j = 0 ∧ b = c ∨ i = m ∧ j = n ∧ b = f) := by
  obtain ⟨e, ends, _, pe⟩ := P.edge
  obtain ⟨g, ends', _, qg⟩ := Q.edge
  have ne : e ≠ g := by
    rintro rfl
    rcases ends with ⟨u, v⟩ | ⟨u, v⟩ <;> rcases ends' with ⟨u', v'⟩ | ⟨u', v'⟩ <;> omega
  obtain ⟨x, hx, px, xp⟩ := pe i hi
  obtain ⟨y, hy, qy, yq⟩ := qg j hj
  obtain ⟨eq, adj⟩ := h.2 e x hx g y hy
  rw [px, qy]
  refine ⟨fun e => ne (eq.mp e).1, adj.trans ?_⟩
  simp only [ne_eq, ne, false_and, false_or, not_false_eq_true, true_and, xp, yq]
  constructor
  · rintro ⟨z, (⟨_, _⟩ | ⟨_, _⟩), (⟨_, _⟩ | ⟨_, _⟩)⟩ <;> omega
  · rintro (⟨i0, j0, ac⟩ | ⟨i0, jn, af⟩ | ⟨im, j0, bc⟩ | ⟨im, jn, bf⟩)
    · exact ⟨a, .inl ⟨i0, rfl⟩, .inl ⟨j0, ac⟩⟩
    · exact ⟨a, .inl ⟨i0, rfl⟩, .inr ⟨jn, af⟩⟩
    · exact ⟨b, .inr ⟨im, rfl⟩, .inl ⟨j0, bc⟩⟩
    · exact ⟨b, .inr ⟨im, rfl⟩, .inr ⟨jn, bf⟩⟩

private def Parallel (G : SimpleGraph V) (p : ℕ → V) (m : ℕ) (q : ℕ → V) (n : ℕ) : Prop :=
  ∀ i ≤ m, ∀ j ≤ n, Link G (p i) (q j) (i = 0 ∧ j = 0 ∨ i = m ∧ j = n)

private theorem Parallel.symm (h : Parallel G p m q n) : Parallel G q n p m :=
  fun i hi j hj => (h j hj i hi).swap.change (by tauto)

/-- A route through a third corner is induced. -/
private theorem bend (h : TetraLine G d w) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (Q : Leg G d w a c q n) (R : Leg G d w c b r k) :
    InducedSeq G (joinSeq q n r) (n + k + 1) := by
  refine Q.path.join R.path fun i hi j hj => ?_
  exact (Q.cross h R (by omega) hi hj).change (by omega)

/-- The branch and a route via a third corner form two parallel rungs. -/
private theorem direct (h : TetraLine G d w) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (P : Leg G d w a b p m) (Q : Leg G d w a c q n) (R : Leg G d w c b r k) :
    Parallel G p m (joinSeq q n r) (n + k + 1) := by
  intro i hi j hj
  by_cases jn : j ≤ n
  · rw [joinSeq_left jn]
    exact (P.cross h Q (by omega) hi jn).change (by omega)
  · rw [joinSeq_right (show n < j by omega)]
    exact (P.cross h R (by omega) hi (show j - (n + 1) ≤ k by omega)).change (by omega)

/-- Routes via distinct intermediate corners form two parallel rungs. -/
private theorem indirect (h : TetraLine G d w) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (af : a ≠ f) (bf : b ≠ f) (cf : c ≠ f) (Q : Leg G d w a c q n) (R : Leg G d w c b r k)
    (S : Leg G d w a f s l) (T : Leg G d w f b t j) :
    Parallel G (joinSeq q n r) (n + k + 1) (joinSeq s l t) (l + j + 1) := by
  intro x hx y hy
  by_cases xn : x ≤ n
  · rw [joinSeq_left xn]
    by_cases yl : y ≤ l
    · rw [joinSeq_left yl]
      exact (Q.cross h S (by omega) xn yl).change (by omega)
    · rw [joinSeq_right (show l < y by omega)]
      exact (Q.cross h T (by omega) xn (show y - (l + 1) ≤ j by omega)).change (by omega)
  · rw [joinSeq_right (show n < x by omega)]
    have xk : x - (n + 1) ≤ k := by omega
    by_cases yl : y ≤ l
    · rw [joinSeq_left yl]
      exact (R.cross h S (by omega) xk yl).change (by omega)
    · rw [joinSeq_right (show l < y by omega)]
      have yj : y - (l + 1) ≤ j := by omega
      exact (R.cross h T (by omega) xk yj).change (by omega)

private theorem short_rungs (np : ¬HasLongPrism G) (P : InducedSeq G p m)
    (Q : InducedSeq G q n) (R : InducedSeq G r k) (pm : 0 < m) (qn : 0 < n) (rk : 0 < k)
    (pq : Parallel G p m q n) (pr : Parallel G p m r k) (qr : Parallel G q n r k) :
    m = 1 ∧ n = 1 ∧ k = 1 := by
  by_contra bad
  refine np ⟨![m, n, k], ![p, q, r], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    exacts [pm, qn, rk]
  · rcases (show 2 ≤ m ∨ 2 ≤ n ∨ 2 ≤ k by omega) with a | a | a
    exacts [⟨0, a⟩, ⟨1, a⟩, ⟨2, a⟩]
  · intro i
    fin_cases i
    exacts [P, Q, R]
  · intro i j ij
    fin_cases i <;> fin_cases j
    · exact (ij rfl).elim
    · exact pq
    · exact pr
    · exact pq.symm
    · exact (ij rfl).elim
    · exact qr
    · exact pr.symm
    · exact qr.symm
    · exact (ij rfl).elim

/-- Without a long prism the branch has two edges, its four neighbours one each. -/
private theorem short (h : TetraLine G d w) (np : ¬HasLongPrism G) (ab : a ≠ b)
    (ac : a ≠ c) (bc : b ≠ c) (af : a ≠ f) (bf : b ≠ f) (cf : c ≠ f)
    (P : Leg G d w a b p m) (Q : Leg G d w a c q n) (R : Leg G d w c b r k)
    (S : Leg G d w a f s l) (T : Leg G d w f b t j) (pos : 0 < m) :
    m = 1 ∧ n = 0 ∧ k = 0 ∧ l = 0 ∧ j = 0 := by
  obtain ⟨u, v, z⟩ := short_rungs np P.path (bend h ab ac bc Q R) (bend h ab af bf S T)
    pos (by omega) (by omega) (direct h ab ac bc P Q R) (direct h ab af bf P S T)
    (indirect h ab ac bc af bf cf Q R S T)
  omega

/-- The two subdivided diagonals give a wheel. The hub is the direct branch `ac`. -/
private theorem small_wheel (h : TetraLine G d w) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (af : a ≠ f) (bf : b ≠ f) (cf : c ≠ f) (P : Leg G d w a b p 1)
    (Q : Leg G d w a c q 0) (R : Leg G d w c b r 0) (S : Leg G d w a f s 0)
    (U : Leg G d w c f u 1) : HasOddWheel G := by
  have h01 : 0 ≤ 1 := Nat.zero_le _
  have pp := P.path 0 1 Nat.one_pos le_rfl
  have uu := U.path 0 1 Nat.one_pos le_rfl
  have rp := R.cross h P (by omega) (i := 0) (j := 0) le_rfl h01
  have pr := P.cross h R (by omega) (i := 1) (j := 0) le_rfl le_rfl
  have pu (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) := P.cross h U (by omega) hi hj
  have ps (i : ℕ) (hi : i ≤ 1) := P.cross h S (by omega) hi (j := 0) le_rfl
  have ru (i : ℕ) (hi : i ≤ 1) := R.cross h U (by omega) (i := 0) le_rfl hi
  have rs := R.cross h S (by omega) (i := 0) (j := 0) le_rfl le_rfl
  have us (i : ℕ) (hi : i ≤ 1) := U.cross h S (by omega) hi (j := 0) le_rfl
  refine wheel ![p 1, r 0, u 0, u 1, s 0, p 0] (q 0) ?_ ?_
  · intro i j ij
    fin_cases i <;> fin_cases j <;> try (exfalso; revert ij; decide)
    · exact pr.change (by simp)
    · exact (pu 1 0 le_rfl h01).change (by simp; omega)
    · exact (pu 1 1 le_rfl le_rfl).change (by simp; omega)
    · exact (ps 1 le_rfl).change (by simp; omega)
    · exact ⟨pp.1.symm, iff_of_true (pp.2.mpr rfl).symm (by decide)⟩
    · exact (ru 0 h01).change (by simp)
    · exact (ru 1 le_rfl).change (by simp; omega)
    · exact rs.change (by simp; omega)
    · exact rp.change (by simp; omega)
    · exact ⟨uu.1, iff_of_true (uu.2.mpr rfl) (by decide)⟩
    · exact (us 0 h01).change (by simp; omega)
    · exact (pu 0 0 h01 h01).swap.change (by simp; omega)
    · exact (us 1 le_rfl).change (by simp)
    · exact (pu 0 1 h01 le_rfl).swap.change (by simp; omega)
    · exact (ps 0 h01).swap.change (by simp)
  · intro i
    fin_cases i
    · exact (P.cross h Q (by omega) (i := 1) (j := 0) le_rfl le_rfl).change (by simp; omega)
    · exact (R.cross h Q (by omega) (i := 0) (j := 0) le_rfl le_rfl).change (by simp)
    · exact (U.cross h Q (by omega) (i := 0) (j := 0) h01 le_rfl).change (by simp)
    · exact (U.cross h Q (by omega) (i := 1) (j := 0) le_rfl le_rfl).change (by simp; omega)
    · exact (S.cross h Q (by omega) (i := 0) (j := 0) le_rfl le_rfl).change (by simp)
    · exact (P.cross h Q (by omega) (i := 0) (j := 0) h01 le_rfl).change (by simp)

/-- Two-colouring the corners forces a subdivision on at least one branch. -/
private theorem subdivided (h : TetraLine G d w) : ∃ e, 2 ≤ d e := by
  obtain ⟨side, col⟩ := h.1
  by_contra! small
  have diff (x y : Fin 4) (xy : x < y) : side x ≠ side y := by
    let e : Branch := ⟨(x, y), xy⟩
    have len : d e = 1 := by have := (col e).1; have := small e; omega
    exact (col e).2.mp (by rw [len]; exact odd_one)
  have two : ∀ a b c : Bool, a ≠ b → a ≠ c → b ≠ c → False := by decide
  exact two _ _ _ (diff 0 1 (by decide)) (diff 0 2 (by decide)) (diff 1 2 (by decide))

private theorem wheel_of_short (h : TetraLine G d w) (np : ¬HasLongPrism G) : HasOddWheel G := by
  classical
  obtain ⟨side, col⟩ := h.1
  obtain ⟨e₀, h₀⟩ := subdivided h
  obtain ⟨e, _, high⟩ := Finset.exists_max_image (Finset.univ : Finset Branch) d
    ⟨e₀, Finset.mem_univ _⟩
  have choose : ∀ e : Branch, ∃ c f : Fin 4, e.val.1 ≠ c ∧ e.val.2 ≠ c ∧ e.val.1 ≠ f ∧
      e.val.2 ≠ f ∧ c ≠ f := by decide +kernel
  obtain ⟨c, f, ac, bc, af, bf, cf⟩ := choose e
  have P := forward h e
  obtain ⟨q, n, Q⟩ := leg h ac
  obtain ⟨r, k, R⟩ := leg h bc.symm
  obtain ⟨s, l, S⟩ := leg h af
  obtain ⟨t, j, T⟩ := leg h bf.symm
  obtain ⟨u, o, U⟩ := leg h cf
  have large := high e₀ (Finset.mem_univ _)
  obtain ⟨one, rfl, rfl, rfl, rfl⟩ := short h np e.property.ne ac bc af bf cf P Q R S T
    (by omega)
  rw [one] at P
  have different₁ := (Q.parity col).mp odd_one
  have different₂ := (S.parity col).mp odd_one
  have same : ∀ x y z : Bool, x ≠ y → x ≠ z → y = z := by decide
  have even : ¬Odd (o + 1) := fun a => (U.parity col).mp a (same _ _ _ different₁ different₂)
  obtain ⟨g, _, len, _⟩ := U.edge
  have bound := high g (Finset.mem_univ _)
  have o1 : o = 1 := by rw [Nat.odd_iff] at even; omega
  subst o
  exact small_wheel h e.property.ne ac bc af bf cf P Q R S U

end TetraRoutes

/- A graph that contains the rook without a corner as an induced subgraph contains an odd wheel. -/
public theorem Internal.HasRookCorner.oddWheel (h : HasRookCorner G) : HasOddWheel G :=
  TetraRoutes.rook h

/-- A line graph in `G` of a bipartite subdivision of `K₄` supplies a long prism or an odd wheel.
Neither finiteness nor the Berge property of `G` is needed. -/
public theorem HasTetraLine.longPrism_or_oddWheel (h : HasTetraLine G) :
    HasLongPrism G ∨ HasOddWheel G := by
  obtain ⟨_, _, h⟩ := h
  by_cases hp : HasLongPrism G
  · exact .inl hp
  · exact .inr (TetraRoutes.wheel_of_short h hp)

/- A graph satisfying `Poor` cannot contain an induced eight-cell rook. -/
public theorem Poor.corner (h : Poor G) : ¬HasRookCorner G := fun r => h.wheel r.oddWheel

/-- The prism and odd wheel exclusions in `Poor` rule out line graphs of bipartite subdivisions
of `K₄`, including degenerate appearances. -/
public theorem Poor.tetra (h : Poor G) : ¬HasTetraLine G :=
  fun t => t.longPrism_or_oddWheel.elim h.prism h.wheel

end SimpleGraph.Berge
