/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwoDefs
import CSLibExt.Complexity.NPComplete.BetweennessSatDecPolyManyOneRedBetweenness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card

/-!
# SAT reduces to FEASIBLE REGISTER ASSIGNMENT with out-degree at most 2

`satDec_polyManyOneRed_feasibleRegisterAssignmentOutDegreeAtMostTwo` composes the reduction
from SAT to BETWEENNESS (`Betweenness.satDec_polyManyOneRed_betweenness`) with the map `convert`
from BETWEENNESS instances.

For a BETWEENNESS instance `(n, T)` that passes the test `good` (every triple of `T` names three
pairwise distinct elements below `n`), `convert` first replaces each entry of a triple by the
position of its first occurrence in the list `elems T` of the elements named by `T`, and then
replaces each triple `(a, b, c)` by the two constraints `(a, b, c)` and `(c, a, b)`. A constraint
`(x, y, z)` asks that the position of `x` be below both or above both positions of `y` and `z`. The
instance `build m C` for `m` labels and a list `C` of `M` constraints has these vertices:
* for each label `e < m`, the copies `e₀, …, e_M`, where `e_{j+1}` has the operand `e_j`; the
  copies `e₀, …, e_{M-1}` have register `0`, and `e_M` has register `1 + M + e`;
* for each constraint `q = (x, y, z)`, two vertices `U_q` and `W_q` without operands, both with
  register `1 + q`; the copy `x_q` has the operand `U_q`, and the copies `y_q` and `z_q` have the
  operand `W_q`.
When the three labels of each constraint are pairwise distinct and below `m`, as they are for an
instance that passes `good`, every vertex has at most two operands. The bound is `K = 1 + M + m`.
A BETWEENNESS bit string that does not decode, and an instance that fails `good`, map to
`reject`, whose bound `K = 0` makes it malformed.

In a computation, when `M ≥ 1`, register `0` keeps the copies of two distinct labels in disjoint
stretches of steps, so the labels are ordered by the steps of their first copies. If `x_q` came
after one of `y_q`, `z_q` and before the other, then `U_q` and `W_q` would both be held at the step
that computes `x_q`. Conversely, an order of the labels that satisfies every constraint gives a
computation: the copies of the labels are computed label by label in that order, each vertex `U_q`,
`W_q` just before its first user. The map is polynomial-time by the `PolyRaw` combinators.

Sources for the NP-hardness of FEASIBLE REGISTER ASSIGNMENT with out-degree at most 2 and of
BETWEENNESS: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979) (not read; unverified), p. 272, problem [PO2] FEASIBLE
REGISTER ASSIGNMENT, and BETWEENNESS; R. Sethi, *Complete register allocation problems*, SIAM
Journal on Computing 4 (1975), 226-248, doi:10.1137/0204020 (not read; unverified);
J. Opatrny, *Total ordering problem*, SIAM Journal on Computing 8 (1979), 111-114 (not read;
unverified). The construction above is not taken from these works.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwo

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open FeasibleRegisterAssignment (FeasibleRegisterAssignmentInstance
  FeasibleRegisterAssignmentFeasible toRegisterSufficiency)
open RegisterSufficiency (Graph)

/-! ### Computations from keys, and keys from computations -/

/-- For an instance whose register indices are all below `K`, a computation exists when an
injective key orders each operand before its users and, for any two distinct vertices with one
register, one of them has a user and each of its users has a key at most the key of the other. -/
private theorem feasible_of_key (i : FeasibleRegisterAssignmentInstance)
    (key : Fin i.1 → ℕ) (hinj : Function.Injective key)
    (htop : ∀ x y, (Graph (toRegisterSufficiency i)).Adj x y → key y < key x)
    (hreg : ∀ x y : Fin i.1, x ≠ y → i.2.2.2.getD x 0 = i.2.2.2.getD y 0 →
      ((∃ c, (Graph (toRegisterSufficiency i)).Adj c x) ∧
          ∀ c, (Graph (toRegisterSufficiency i)).Adj c x → key c ≤ key y) ∨
      ((∃ c, (Graph (toRegisterSufficiency i)).Adj c y) ∧
          ∀ c, (Graph (toRegisterSufficiency i)).Adj c y → key c ≤ key x))
    (hK : ∀ x : Fin i.1, i.2.2.2.getD x 0 < i.2.2.1) :
    FeasibleRegisterAssignmentFeasible i := by
  classical
  set G := Graph (toRegisterSufficiency i) with hG
  let r : Fin i.1 → ℕ := fun x => (Finset.univ.filter fun y => key y < key x).card
  have hmono : ∀ x y, key x < key y → r x < r y := fun x y h => by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun he => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; omega
    · have hx : x ∈ Finset.univ.filter fun z => key z < key y := by simp [h]
      rw [← he] at hx; simp at hx
  have hr_lt : ∀ x, r x < i.1 := fun x => by
    have hs : (Finset.univ.filter fun y => key y < key x) ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => ?_⟩
      have hx : x ∈ Finset.univ.filter fun y => key y < key x := by
        rw [h]; exact Finset.mem_univ x
      simp at hx
    simpa using Finset.card_lt_card hs
  have hiff : ∀ x y, r x < r y ↔ key x < key y := fun x y => by
    refine ⟨fun h => ?_, hmono x y⟩
    by_contra h'
    rcases (not_lt.mp h').lt_or_eq with h' | h'
    · exact absurd (hmono _ _ h') (by omega)
    · rw [hinj h'] at h; omega
  have hle : ∀ x y, key x ≤ key y → r x ≤ r y := fun x y h => by
    rcases h.lt_or_eq with h | h
    · exact (hmono x y h).le
    · rw [hinj h]
  have hreq : ∀ x y, r x = r y → x = y := fun x y h => by
    by_contra hne
    rcases lt_or_gt_of_ne (fun e => hne (hinj e)) with hl | hl
    · exact absurd (hmono x y hl) (by omega)
    · exact absurd (hmono y x hl) (by omega)
  have hrinj : Function.Injective fun x => (⟨r x, hr_lt x⟩ : Fin i.1) := fun x y h =>
    hreq x y (congrArg Fin.val h)
  let e : Fin i.1 ≃ Fin i.1 := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hrinj)
  have hek : ∀ k : Fin i.1, r (e.symm k) = k := fun k => by
    have h := congrArg Fin.val (e.apply_symm_apply k)
    exact h
  have hS : ∀ k : ℕ, ∀ x y : Fin i.1,
      (r x < k ∧ ((∀ c, ¬ G.Adj c x) ∨ ∃ c, G.Adj c x ∧ k ≤ r c)) →
      (r y < k ∧ ((∀ c, ¬ G.Adj c y) ∨ ∃ c, G.Adj c y ∧ k ≤ r c)) →
      i.2.2.2.getD x 0 = i.2.2.2.getD y 0 → x = y := by
    intro k x y hx hy hxy
    by_contra hne
    rcases hreg x y hne hxy with ⟨⟨c0, hc0⟩, hall⟩ | ⟨⟨c0, hc0⟩, hall⟩
    · rcases hx.2 with hroot | ⟨c, hc, hk⟩
      · exact hroot c0 hc0
      · have := hle _ _ (hall c hc); omega
    · rcases hy.2 with hroot | ⟨c, hc, hk⟩
      · exact hroot c0 hc0
      · have := hle _ _ (hall c hc); omega
  refine ⟨e.symm, fun k => Finset.univ.filter fun x => r x < k ∧
    ((∀ c, ¬ G.Adj c x) ∨ ∃ c, G.Adj c x ∧ (k : ℕ) ≤ r c), ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    calc _ ≤ (Finset.range i.2.2.1).card := by
          refine Finset.card_le_card_of_injOn (fun x => i.2.2.2.getD x 0) ?_ ?_
          · intro x _; exact Finset.mem_range.mpr (hK x)
          · intro x hx y hy hxy
            simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hx hy
            exact hS k x y hx hy hxy
      _ = _ := Finset.card_range _
  · ext x; simp
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_lt u, Or.inl hu⟩
  · intro k
    have hk := hek k
    refine ⟨?_, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
      refine ⟨by omega, ?_⟩
      by_cases h : ∃ c, G.Adj c (e.symm k)
      · obtain ⟨c, hc⟩ := h
        exact Or.inr ⟨c, hc, by have := hmono _ _ (htop _ _ hc); omega⟩
      · push Not at h; exact Or.inl h
    · intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.val_succ, Fin.val_castSucc] at hx ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hx
      have : r x ≠ k := fun h => h3 (hreq _ _ (h.trans hk.symm))
      refine ⟨by omega, ?_⟩
      rcases h2 with h2 | ⟨c, hc, hc'⟩
      · exact Or.inl h2
      · exact Or.inr ⟨c, hc, by omega⟩
    · intro u hu
      have := hmono _ _ (htop _ _ hu)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.val_castSucc]; omega,
        Or.inr ⟨e.symm k, hu, by rw [Fin.val_castSucc]; omega⟩⟩
  · intro k _ u hu w hw huw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    exact hS k u w hu hw huw

/-- Facts about a computation: the step `t` at which a vertex is computed is injective in the
vertex, operands are computed before their users, and, for two distinct vertices `x`, `y` with one
register and users `c` of `x` and `d` of `y`, no `j` satisfies both `t x < j ≤ t c` and
`t y < j ≤ t d`. -/
private theorem key_of_feasible (i : FeasibleRegisterAssignmentInstance)
    (h : FeasibleRegisterAssignmentFeasible i) :
    ∃ t : Fin i.1 → ℕ, Function.Injective t ∧
      (∀ c x, (Graph (toRegisterSufficiency i)).Adj c x → t x < t c) ∧
      (∀ c d x y : Fin i.1, ∀ j : ℕ, (Graph (toRegisterSufficiency i)).Adj c x →
        (Graph (toRegisterSufficiency i)).Adj d y → x ≠ y →
        i.2.2.2.getD x 0 = i.2.2.2.getD y 0 →
        t x < j → j ≤ t c → t y < j → j ≤ t d → False) := by
  classical
  obtain ⟨v, S, -, h0, -, hstep, hreg⟩ := h
  let S' : ℕ → Finset (Fin i.1) := fun j => if hj : j < i.1 + 1 then S ⟨j, hj⟩ else ∅
  let t : Fin i.1 → ℕ := fun x => v.symm x
  have hS'lt : ∀ j u, u ∈ S' j → j < i.1 + 1 := fun j u hu => by
    by_contra hj
    have h' : S' j = ∅ := dite_eq_right hj
    rw [h'] at hu; simp at hu
  have hdown : ∀ j (hj : j < i.1) u, u ∈ S' (j + 1) → u ≠ v ⟨j, hj⟩ → u ∈ S' j := by
    intro j hj u hu hne
    have h2 := (hstep ⟨j, hj⟩).2.1
    have e1 : S' (j + 1) = S ⟨j + 1, by omega⟩ := dite_eq_left (by omega)
    rw [e1] at hu
    have := h2 (Finset.mem_sdiff.mpr ⟨hu, by simpa using hne⟩)
    have e2 : S' j = S ⟨j, by omega⟩ := dite_eq_left (by omega)
    rw [e2]; exact this
  have F4 : ∀ j u, u ∈ S' j → t u < j := by
    intro j; induction j with
    | zero =>
      intro u hu
      have h0' : S' 0 = ∅ := (dite_eq_left (Nat.zero_lt_succ _)).trans h0
      rw [h0'] at hu; simp at hu
    | succ j ih =>
      intro u hu
      have hj : j < i.1 := by have := hS'lt _ _ hu; omega
      by_cases hu' : u = v ⟨j, hj⟩
      · simp [t, hu']
      · have := ih u (hdown j hj u hu hu'); omega
  have F5 : ∀ d m u, u ∈ S' (m + d) → t u < m → u ∈ S' m := by
    intro d; induction d with
    | zero => intro m u hu _; simpa using hu
    | succ d ih =>
      intro m u hu htm
      have hj : m + d < i.1 := by have := hS'lt _ _ hu; omega
      refine ih m u (hdown (m + d) hj u hu fun he => ?_) htm
      have : t u = m + d := by simp [t, he]
      omega
  have F3 : ∀ c x, (Graph (toRegisterSufficiency i)).Adj c x → x ∈ S' (t c) := by
    intro c x hcx
    have h3 := (hstep (v.symm c)).2.2 x (by
      have hc : v (v.symm c) = c := v.apply_symm_apply c
      rw [hc]; exact hcx)
    have e3 : S' (t c) = S ⟨t c, by simp only [t]; omega⟩ := dite_eq_left (by simp only [t]; omega)
    rw [e3]; exact h3
  refine ⟨t, fun x y h => v.symm.injective (Fin.ext h), fun c x hcx => F4 _ _ (F3 c x hcx), ?_⟩
  intro c d x y j hcx hdy hne hxy hx1 hx2 hy1 hy2
  have hxj : x ∈ S' j := F5 (t c - j) j x (by rw [Nat.add_sub_cancel' hx2]; exact F3 c x hcx) hx1
  have hyj : y ∈ S' j := F5 (t d - j) j y (by rw [Nat.add_sub_cancel' hy2]; exact F3 d y hdy) hy1
  have hj : j < i.1 + 1 := hS'lt _ _ hxj
  have e4 : S' j = S ⟨j, hj⟩ := dite_eq_left hj
  rw [e4] at hxj hyj
  exact hne (hreg ⟨j, hj⟩ (by simp; omega) x hxj y hyj hxy)


/-! ### The instance built from ordering constraints -/

private abbrev Tri := ℕ × ℕ × ℕ

/-- The number of the vertex `e_j`, copy `j` of label `e`. -/
private def cp (M e j : ℕ) : ℕ := j + (M + 1) * e

/-- The number of the gadget vertex `U_q` (for `b = 0`) or `W_q` (for `b = 1`). -/
private def lf (n M q b : ℕ) : ℕ := n * (M + 1) + (b + 2 * q)

private def size (n M : ℕ) : ℕ := n * (M + 1) + M * 2

private def chainArcs (n M : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun e => (List.range M).map fun j => (cp M e (j + 1), cp M e j)

private def gadgetArcs (n : ℕ) (C : List Tri) : List (ℕ × ℕ) :=
  C.zipIdx.flatMap fun cq => [(cp C.length cq.1.1 cq.2, lf n C.length cq.2 0),
    (cp C.length cq.1.2.1 cq.2, lf n C.length cq.2 1),
    (cp C.length cq.1.2.2 cq.2, lf n C.length cq.2 1)]

private def regOf (n M v : ℕ) : ℕ :=
  if v < n * (M + 1) then
    (if v - (M + 1) * (v / (M + 1)) < M then 0 else 1 + M + v / (M + 1))
  else 1 + (v - n * (M + 1)) / 2

private def build (n : ℕ) (C : List Tri) : FeasibleRegisterAssignmentInstance :=
  (size n C.length, chainArcs n C.length ++ gadgetArcs n C, 1 + C.length + n,
    (List.range (size n C.length)).map (regOf n C.length))

/-- Every triple of `C` names three pairwise distinct labels below `n`. -/
private def Good (n : ℕ) (C : List Tri) : Prop :=
  ∀ c ∈ C, c.1 < n ∧ c.2.1 < n ∧ c.2.2 < n ∧ c.1 ≠ c.2.1 ∧ c.1 ≠ c.2.2 ∧ c.2.1 ≠ c.2.2

private abbrev V (n M : ℕ) := Fin n × Fin (M + 1) ⊕ Fin M × Fin 2

private def E (n M : ℕ) : V n M ≃ Fin (size n M) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

private theorem E_inl {n M : ℕ} (e : Fin n) (j : Fin (M + 1)) :
    ((E n M (.inl (e, j)) : Fin (size n M)) : ℕ) = cp M e j := by
  rfl

private theorem E_inr {n M : ℕ} (q : Fin M) (b : Fin 2) :
    ((E n M (.inr (q, b)) : Fin (size n M)) : ℕ) = lf n M q b := by
  rfl

private theorem cp_inj {M e e' j j' : ℕ} (hj : j < M + 1) (hj' : j' < M + 1)
    (h : cp M e j = cp M e' j') : e = e' ∧ j = j' := by
  have h1 := congrArg (· % (M + 1)) h
  have h2 := congrArg (· / (M + 1)) h
  simp only [cp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj',
    Nat.add_mul_div_left _ _ (Nat.succ_pos M), Nat.div_eq_of_lt hj,
    Nat.div_eq_of_lt hj'] at h1 h2
  exact ⟨by omega, h1⟩

private theorem cp_lt {M e j n : ℕ} (he : e < n) (hj : j < M + 1) : cp M e j < n * (M + 1) := by
  unfold cp
  have : (M + 1) * e + (M + 1) ≤ n * (M + 1) := by
    rw [mul_comm n]; exact Nat.mul_succ (M + 1) e ▸ Nat.mul_le_mul_left _ he
  omega

private theorem mem_chainArcs {n M u w : ℕ} :
    (u, w) ∈ chainArcs n M ↔ ∃ e < n, ∃ j < M, u = cp M e (j + 1) ∧ w = cp M e j := by
  simp only [chainArcs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨e, he, j, hj, h1, h2⟩; exact ⟨e, he, j, hj, h1.symm, h2.symm⟩
  · rintro ⟨e, he, j, hj, h1, h2⟩; exact ⟨e, he, j, hj, h1.symm, h2.symm⟩

private theorem mem_gadgetArcs {n u w : ℕ} {C : List Tri} :
    (u, w) ∈ gadgetArcs n C ↔ ∃ q, ∃ h : q < C.length,
      (u = cp C.length C[q].1 q ∧ w = lf n C.length q 0) ∨
      (u = cp C.length C[q].2.1 q ∧ w = lf n C.length q 1) ∨
      (u = cp C.length C[q].2.2 q ∧ w = lf n C.length q 1) := by
  simp only [gadgetArcs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨c, q⟩, hm, h⟩
    rw [List.mem_zipIdx_iff_getElem?] at hm
    obtain ⟨hq, hc⟩ := List.getElem?_eq_some_iff.mp hm
    exact ⟨q, hq, by rw [hc]; exact h⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨(C[q], q), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hq), h⟩

/-- The arcs on the vertex type: the copy `e_{j+1}` uses `e_j`, and the copy `e_q` uses `U_q` when
`e` is the first label of constraint `q`, and `W_q` when `e` is its second or third label. -/
private def adjV {n : ℕ} (C : List Tri) : V n C.length → V n C.length → Prop
  | .inl (e, j), .inl (e', j') => e = e' ∧ (j : ℕ) = j' + 1
  | .inl (e, j), .inr (q, b) => (j : ℕ) = q ∧
      (((b : ℕ) = 0 ∧ (e : ℕ) = C[(q : ℕ)].1) ∨
        ((b : ℕ) = 1 ∧ ((e : ℕ) = C[(q : ℕ)].2.1 ∨ (e : ℕ) = C[(q : ℕ)].2.2)))
  | .inr _, _ => False

private theorem adj_iff {n : ℕ} {C : List Tri} (hC : Good n C) (a b : V n C.length) :
    (Graph (toRegisterSufficiency (build n C))).Adj (E n C.length a) (E n C.length b) ↔
      adjV C a b := by
  change (((E n C.length a : Fin _) : ℕ), ((E n C.length b : Fin _) : ℕ)) ∈
    chainArcs n C.length ++ gadgetArcs n C ↔ adjV C a b
  rw [List.mem_append, mem_chainArcs, mem_gadgetArcs]
  have hC' : ∀ q (h : q < C.length), C[q].1 < n ∧ C[q].2.1 < n ∧ C[q].2.2 < n :=
    fun q h => by
      obtain ⟨h1, h2, h3, -⟩ := hC _ (List.getElem_mem h); exact ⟨h1, h2, h3⟩
  rcases a with ⟨e, j⟩ | ⟨q, bb⟩ <;> rcases b with ⟨e', j'⟩ | ⟨q', b'⟩
  · simp only [E_inl, adjV]
    constructor
    · rintro (⟨e0, he0, j0, hj0, h1, h2⟩ | ⟨q, hq, h⟩)
      · obtain ⟨r1, r2⟩ := cp_inj j.isLt (by omega) h1
        obtain ⟨r3, r4⟩ := cp_inj j'.isLt (by omega) h2
        exact ⟨Fin.ext (r1.trans r3.symm), by omega⟩
      · have := cp_lt e'.isLt j'.isLt
        rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> (unfold lf at h; omega)
    · rintro ⟨rfl, h⟩
      exact Or.inl ⟨e, e.isLt, j', by omega, by rw [← h], rfl⟩
  · simp only [E_inl, E_inr, adjV]
    have hl : ∀ bb, (bb : ℕ) < 2 → ∀ qq, lf n C.length q' b' = lf n C.length qq bb →
        (q' : ℕ) = qq ∧ (b' : ℕ) = bb := fun bb hb qq h => by
      have := b'.isLt; unfold lf at h; omega
    constructor
    · rintro (⟨e0, he0, j0, hj0, h1, h2⟩ | ⟨q, hq, h⟩)
      · have := cp_lt he0 (show j0 < C.length + 1 by omega)
        unfold lf at h2; omega
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨r1, r2⟩ := cp_inj j.isLt (by omega) h1
          obtain ⟨r3, r4⟩ := hl 0 (by omega) q h2
          subst r3; exact ⟨r2, Or.inl ⟨r4, r1⟩⟩
        · obtain ⟨r1, r2⟩ := cp_inj j.isLt (by omega) h1
          obtain ⟨r3, r4⟩ := hl 1 (by omega) q h2
          subst r3; exact ⟨r2, Or.inr ⟨r4, Or.inl r1⟩⟩
        · obtain ⟨r1, r2⟩ := cp_inj j.isLt (by omega) h1
          obtain ⟨r3, r4⟩ := hl 1 (by omega) q h2
          subst r3; exact ⟨r2, Or.inr ⟨r4, Or.inr r1⟩⟩
    · rintro ⟨hj, (⟨hb, he⟩ | ⟨hb, he | he⟩)⟩ <;> refine Or.inr ⟨q', q'.isLt, ?_⟩
      · exact Or.inl ⟨by rw [hj, he], by rw [hb]⟩
      · exact Or.inr (Or.inl ⟨by rw [hj, he], by rw [hb]⟩)
      · exact Or.inr (Or.inr ⟨by rw [hj, he], by rw [hb]⟩)
  · simp only [E_inl, E_inr, adjV, iff_false]
    have := q.isLt; have := bb.isLt
    rintro (⟨e0, he0, j0, hj0, h1, h2⟩ | ⟨q0, hq0, h⟩)
    · have := cp_lt he0 (show j0 + 1 < C.length + 1 by omega); unfold lf at h1; omega
    · obtain ⟨h1', h2', h3'⟩ := hC' q0 hq0
      rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · have := cp_lt h1' (show q0 < C.length + 1 by omega); unfold lf at h1; omega
      · have := cp_lt h2' (show q0 < C.length + 1 by omega); unfold lf at h1; omega
      · have := cp_lt h3' (show q0 < C.length + 1 by omega); unfold lf at h1; omega
  · simp only [E_inr, adjV, iff_false]
    have := q.isLt; have := bb.isLt
    rintro (⟨e0, he0, j0, hj0, h1, h2⟩ | ⟨q0, hq0, h⟩)
    · have := cp_lt he0 (show j0 + 1 < C.length + 1 by omega); unfold lf at h1; omega
    · obtain ⟨h1', h2', h3'⟩ := hC' q0 hq0
      rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · have := cp_lt h1' (show q0 < C.length + 1 by omega); unfold lf at h1; omega
      · have := cp_lt h2' (show q0 < C.length + 1 by omega); unfold lf at h1; omega
      · have := cp_lt h3' (show q0 < C.length + 1 by omega); unfold lf at h1; omega

private theorem adj_iff' {n : ℕ} {C : List Tri} (hC : Good n C)
    (x y : Fin (size n C.length)) :
    (Graph (toRegisterSufficiency (build n C))).Adj x y ↔
      adjV C ((E n C.length).symm x) ((E n C.length).symm y) := by
  have h := adj_iff hC ((E n C.length).symm x) ((E n C.length).symm y)
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h

/-- The register of a vertex. -/
private def regV {n : ℕ} (M : ℕ) : V n M → ℕ
  | .inl (e, j) => if (j : ℕ) < M then 0 else 1 + M + e
  | .inr (q, _) => 1 + q

private theorem regOf_lf {n M q b : ℕ} (hb : b < 2) : regOf n M (lf n M q b) = 1 + q := by
  unfold regOf lf
  rw [ite_eq_right (by omega)]
  omega

private theorem reg_E {n : ℕ} {C : List Tri} (a : V n C.length) :
    (build n C).2.2.2.getD (E n C.length a : ℕ) 0 = regV C.length a := by
  have hlt := (E n C.length a).isLt
  simp only [build, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
    Option.map_some, Option.getD_some]
  rcases a with ⟨e, j⟩ | ⟨q, b⟩
  · rw [E_inl]
    have h1 := cp_lt e.isLt j.isLt
    have h2 : cp C.length e j / (C.length + 1) = e := by
      simp only [cp, Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt j.isLt,
        zero_add]
    simp only [regOf, h1, ite_true, h2, regV]
    have h3 : cp C.length e j - (C.length + 1) * e = j := by simp [cp]
    rw [h3]
  · rw [E_inr, regOf_lf b.isLt]; rfl

private theorem regOf_lt {n M v : ℕ} (hv : v < size n M) : regOf n M v < 1 + M + n := by
  unfold regOf
  split_ifs with h1 h2
  · omega
  · have : v / (M + 1) < n := (Nat.div_lt_iff_lt_mul (Nat.succ_pos M)).mpr h1
    omega
  · unfold size at hv; omega

private theorem chain_nodup (n M : ℕ) : (chainArcs n M).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun e _ => ?_, ?_⟩
  · refine List.Nodup.map_on (fun j hj j' hj' h => ?_) List.nodup_range
    have := (cp_inj (M := M) (by simp at hj; omega) (by simp at hj'; omega)
      (Prod.mk.inj h).2).2
    exact this
  · refine List.nodup_range.pairwise_of_forall_ne fun e he e' he' hne => ?_
    intro a ha ha'
    simp only [List.mem_map, List.mem_range] at ha ha'
    obtain ⟨j, hj, rfl⟩ := ha
    obtain ⟨j', hj', h⟩ := ha'
    exact hne (cp_inj (M := M) (by omega) (by omega) (Prod.mk.inj h).2).1.symm

private theorem gadget_nodup {n : ℕ} {C : List Tri} (hC : Good n C) :
    (gadgetArcs n C).Nodup := by
  have hmem : ∀ cq ∈ C.zipIdx, cq.2 < C.length ∧ C[cq.2]? = some cq.1 := fun cq h => by
    have h' := List.mem_zipIdx_iff_getElem?.mp h
    exact ⟨(List.getElem?_eq_some_iff.mp h').1, h'⟩
  have hzn : C.zipIdx.Nodup := by
    refine List.Nodup.of_map Prod.snd ?_
    rw [List.zipIdx_map_snd]; exact List.nodup_range'
  refine List.nodup_flatMap.mpr ⟨fun cq hcq => ?_, ?_⟩
  · obtain ⟨hq, hc⟩ := hmem cq hcq
    obtain ⟨-, -, -, -, -, hyz⟩ := hC cq.1 (List.mem_of_getElem? hc)
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_,
      List.nodup_singleton _⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> (have := (Prod.mk.inj h).2; unfold lf at this; omega)
    · simp only [List.mem_singleton] at h
      exact hyz (cp_inj (by omega) (by omega) (Prod.mk.inj h).1).1
  · refine hzn.pairwise_of_forall_ne fun cq hcq cq' hcq' hne => ?_
    obtain ⟨hq, hc⟩ := hmem cq hcq
    obtain ⟨hq', hc'⟩ := hmem cq' hcq'
    have hqq : cq.2 ≠ cq'.2 := fun h => hne (Prod.ext (by
      rw [h] at hc; exact Option.some.inj (hc.symm.trans hc')) h)
    intro a ha ha'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ha'
    rcases ha with rfl | rfl | rfl <;> rcases ha' with h | h | h <;>
      (have := (Prod.mk.inj h).2; unfold lf at this; omega)

private theorem build_wf {n : ℕ} {C : List Tri} (hC : Good n C) : WellFormed (build n C) := by
  have hC' : ∀ q (h : q < C.length), C[q].1 < n ∧ C[q].2.1 < n ∧ C[q].2.2 < n :=
    fun q h => by
      obtain ⟨h1, h2, h3, -⟩ := hC _ (List.getElem_mem h); exact ⟨h1, h2, h3⟩
  refine ⟨⟨⟨?_, ?_, ?_, by simp [build, toRegisterSufficiency]⟩, by simp [build], ?_⟩, ?_⟩
  · refine List.Nodup.append (chain_nodup n C.length) (gadget_nodup hC) ?_
    intro a ha ha'
    obtain ⟨u, w⟩ := a
    obtain ⟨e, he, j, hj, -, rfl⟩ := mem_chainArcs.mp ha
    obtain ⟨q, hq, h⟩ := mem_gadgetArcs.mp ha'
    have := cp_lt (M := C.length) he (show j < C.length + 1 by omega)
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> (unfold lf at h; omega)
  · intro a ha
    obtain ⟨u, w⟩ := a
    change (u, w) ∈ chainArcs n C.length ++ gadgetArcs n C at ha
    change u < size n C.length ∧ w < size n C.length
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨e, he, j, hj, rfl, rfl⟩ := mem_chainArcs.mp ha
      have h1 := cp_lt (M := C.length) he (show j + 1 < C.length + 1 by omega)
      have h2 := cp_lt (M := C.length) he (show j < C.length + 1 by omega)
      unfold size; omega
    · obtain ⟨q, hq, h⟩ := mem_gadgetArcs.mp ha
      obtain ⟨h1', h2', h3'⟩ := hC' q hq
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := cp_lt (M := C.length) h1' (show q < C.length + 1 by omega)
        unfold size lf; omega
      · have := cp_lt (M := C.length) h2' (show q < C.length + 1 by omega)
        unfold size lf; omega
      · have := cp_lt (M := C.length) h3' (show q < C.length + 1 by omega)
        unfold size lf; omega
  · let φ : V n C.length → ℕ := fun a => match a with
      | .inl (_, j) => j + 1
      | .inr _ => 0
    have hφ : ∀ x y, (Graph (toRegisterSufficiency (build n C))).Adj x y →
        φ ((E n C.length).symm y) < φ ((E n C.length).symm x) := by
      intro x y h
      have h' := (adj_iff' hC x y).mp h
      revert h'
      rcases (E n C.length).symm x with ⟨e, j⟩ | ⟨q, b⟩ <;>
        rcases (E n C.length).symm y with ⟨e', j'⟩ | ⟨q', b'⟩ <;> intro h' <;>
        simp only [adjV, φ] at h' ⊢ <;> omega
    intro v hv
    have key : ∀ a b, Relation.TransGen (Graph (toRegisterSufficiency (build n C))).Adj a b →
        φ ((E n C.length).symm b) < φ ((E n C.length).symm a) := by
      intro a b h
      induction h with
      | single h => exact hφ _ _ h
      | tail _ h ih => exact (hφ _ _ h).trans ih
    exact lt_irrefl _ (key v v hv)
  · intro r hr
    simp only [build, List.mem_map, List.mem_range] at hr
    obtain ⟨v, hv, rfl⟩ := hr
    exact regOf_lt hv
  · intro x
    have hx : x = E n C.length ((E n C.length).symm x) := (Equiv.apply_symm_apply _ _).symm
    rcases hs : (E n C.length).symm x with ⟨e, j⟩ | ⟨q, b⟩
    · let p : Fin (toRegisterSufficiency (build n C)).1 :=
        E n C.length (.inl (e, ⟨(j : ℕ) - 1, by omega⟩))
      let l : Fin (toRegisterSufficiency (build n C)).1 := if h : (j : ℕ) < C.length then
        E n C.length (.inr (⟨j, h⟩, if (e : ℕ) = (C.getD j (0, 0, 0)).1 then 0 else 1)) else p
      have hsub : {u | (Graph (toRegisterSufficiency (build n C))).Adj x u} ⊆ {p, l} := by
        intro u hu
        have h := (adj_iff' hC x u).mp hu
        rw [hs] at h
        have hu' : u = E n C.length ((E n C.length).symm u) := (Equiv.apply_symm_apply _ _).symm
        rw [Set.mem_insert_iff, Set.mem_singleton_iff]
        revert h hu'
        rcases (E n C.length).symm u with ⟨e', j'⟩ | ⟨q', b'⟩
        · rintro ⟨rfl, hj⟩ hu'
          left; rw [hu']
          exact congrArg (fun z => (E n C.length (Sum.inl (e, z)) :
            Fin (toRegisterSufficiency (build n C)).1))
            (Fin.ext (by change (j' : ℕ) = (j : ℕ) - 1; omega))
        · rintro ⟨hj, hb⟩ hu'
          right
          have hjl : (j : ℕ) < C.length := hj ▸ q'.isLt
          have hl : l = E n C.length
              (.inr (⟨j, hjl⟩, if (e : ℕ) = (C.getD j (0, 0, 0)).1 then 0 else 1)) :=
            dite_eq_left hjl
          rw [hl, hu']
          have hg : C.getD j (0, 0, 0) = C[(q' : ℕ)] := by
            rw [hj, List.getD_eq_getElem]
          congr 2
          refine Prod.ext ?_ ?_
          · exact Fin.ext hj.symm
          rcases hb with ⟨hb, he⟩ | ⟨hb, he⟩
          · rw [hg, ite_eq_left he]; exact Fin.ext hb
          · obtain ⟨-, -, -, hxy, hxz, -⟩ := hC _ (List.getElem_mem q'.isLt)
            have hne : (e : ℕ) ≠ C[(q' : ℕ)].1 := by
              rcases he with he | he <;> rw [he] <;> omega
            rw [hg, ite_eq_right hne]; exact Fin.ext hb
      calc _ ≤ ({p, l} : Set (Fin (toRegisterSufficiency (build n C)).1)).ncard :=
            Set.ncard_le_ncard hsub
        _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
    · have : {u | (Graph (toRegisterSufficiency (build n C))).Adj x u} = ∅ := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hu
        have h := (adj_iff' hC x u).mp hu
        rw [hs] at h
        exact h
      simp [this]

/-! ### From a computation to an ordering, and back -/

/-- The position `p c.1` is below both or above both of `p c.2.1` and `p c.2.2`. -/
private def outside (p : ℕ → ℕ) (c : Tri) : Prop :=
  (p c.1 < p c.2.1 ∧ p c.1 < p c.2.2) ∨ (p c.2.1 < p c.1 ∧ p c.2.2 < p c.1)

private theorem exists_cross (g : ℕ → ℕ) (i : ℕ) (h0 : g 0 < i) :
    ∀ j, i ≤ g j → ∃ l < j, g l < i ∧ i ≤ g (l + 1) := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro h
    by_cases hj : i ≤ g j
    · obtain ⟨l, hl, h1, h2⟩ := ih hj; exact ⟨l, by omega, h1, h2⟩
    · exact ⟨j, by omega, by omega, h⟩

private theorem outside_of_feasible {n : ℕ} {C : List Tri} (hC : Good n C)
    (h : FeasibleRegisterAssignmentFeasible (build n C)) :
    ∃ p : ℕ → ℕ, ∀ c ∈ C, outside p c := by
  obtain ⟨t, htinj, htop, hconf⟩ := key_of_feasible _ h
  let T : V n C.length → ℕ := fun a => t (E n C.length a)
  have hadj : ∀ a b, adjV C a b → T b < T a := fun a b hab =>
    htop _ _ ((adj_iff hC a b).mpr hab)
  have hTinj : Function.Injective T := fun a b h => (E n C.length).injective (htinj h)
  have hconfV : ∀ c d a b : V n C.length, ∀ j : ℕ, adjV C c a → adjV C d b → a ≠ b →
      regV C.length a = regV C.length b → T a < j → j ≤ T c → T b < j → j ≤ T d → False := by
    intro c d a b j h1 h2 hne hr ha1 ha2 hb1 hb2
    refine hconf (E n C.length c) (E n C.length d) (E n C.length a) (E n C.length b) j
      ((adj_iff hC _ _).mpr h1) ((adj_iff hC _ _).mpr h2)
      (fun h => hne ((E n C.length).injective h)) ?_ ha1 ha2 hb1 hb2
    rw [reg_E, reg_E]; exact hr
  let g : Fin n → ℕ → ℕ := fun e j =>
    if h : j < C.length + 1 then T (.inl (e, ⟨j, h⟩)) else 0
  have hg : ∀ e j (h : j < C.length + 1), g e j = T (.inl (e, ⟨j, h⟩)) :=
    fun _ _ h => dite_eq_left h
  have hstep : ∀ e j, j < C.length → g e j < g e (j + 1) := fun e j hj => by
    rw [hg e j (by omega), hg e (j + 1) (by omega)]
    exact hadj _ _ ⟨rfl, rfl⟩
  have hmono : ∀ e j, j ≤ C.length → g e 0 ≤ g e j := fun e j => by
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih => intro hj; have := hstep e j (by omega); have := ih (by omega); omega
  have hne : ∀ e e' j j' (hj : j < C.length + 1) (hj' : j' < C.length + 1),
      (e, j) ≠ (e', j') → g e j ≠ g e' j' := by
    intro e e' j j' hj hj' hne h
    rw [hg e j hj, hg e' j' hj'] at h
    have := hTinj h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at this
    exact hne (Prod.ext this.1 (congrArg Fin.val this.2))
  have hblock : ∀ e e' : Fin n, e ≠ e' → 0 < C.length → g e 0 < g e' 0 →
      ∀ j j', j ≤ C.length → j' ≤ C.length → g e j < g e' j' := by
    intro e e' hee he0 hlt j j' hj hj'
    by_contra hcon
    have h1 : g e' j' < g e j := by
      have := hne e e' j j' (by omega) (by omega) (fun h => hee (Prod.mk.inj h).1)
      omega
    have hm' := hmono e' j' hj'
    obtain ⟨l, hl, hl1, hl2⟩ := exists_cross (g e) (g e' 0 + 1) (by omega) j (by omega)
    have h01 := hstep e' 0 he0
    refine hconfV (.inl (e, ⟨l + 1, by omega⟩)) (.inl (e', ⟨1, by omega⟩))
      (.inl (e, ⟨l, by omega⟩)) (.inl (e', ⟨0, by omega⟩)) (g e' 0 + 1) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (fun h => hee (by simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact h.1)) ?_ ?_ ?_ ?_ ?_
    · simp only [regV, show l < C.length by omega, show 0 < C.length by omega, ite_true]
    · rw [← hg e l (by omega)]; exact hl1
    · rw [← hg e (l + 1) (by omega)]; exact hl2
    · rw [← hg e' 0 (by omega)]; omega
    · rw [← hg e' 1 (by omega)]; simp only [zero_add] at h01; omega
  refine ⟨fun x => if h : x < n then g ⟨x, h⟩ 0 else 0, fun c hc => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨hx, hy, hz, hxy, hxz, hyz⟩ := hC _ hc
  simp only [outside, dite_eq_left hx, dite_eq_left hy, dite_eq_left hz]
  have he0 : 0 < C.length := by omega
  set X : Fin n := ⟨C[q].1, hx⟩
  set Y : Fin n := ⟨C[q].2.1, hy⟩
  set Z : Fin n := ⟨C[q].2.2, hz⟩
  have hXY : X ≠ Y := fun h => hxy (congrArg Fin.val h)
  have hXZ : X ≠ Z := fun h => hxz (congrArg Fin.val h)
  have hd1 := hne X Y 0 0 (by omega) (by omega) (fun h => hXY (Prod.mk.inj h).1)
  have hd2 := hne X Z 0 0 (by omega) (by omega) (fun h => hXZ (Prod.mk.inj h).1)
  by_contra hout
  let qq : Fin C.length := ⟨q, hq⟩
  have hU : adjV C (.inl (X, ⟨q, by omega⟩)) (.inr (qq, 0)) := ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hWY : adjV C (.inl (Y, ⟨q, by omega⟩)) (.inr (qq, 1)) := ⟨rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  have hWZ : adjV C (.inl (Z, ⟨q, by omega⟩)) (.inr (qq, 1)) := ⟨rfl, Or.inr ⟨rfl, Or.inr rfl⟩⟩
  have hUW : (Sum.inr (qq, 0) : V n C.length) ≠ .inr (qq, 1) := by simp
  have hreg : regV C.length (Sum.inr (qq, 0) : V n C.length) =
      regV C.length (Sum.inr (qq, 1) : V n C.length) := rfl
  have hUt := hadj _ _ hU
  have hWYt := hadj _ _ hWY
  have hWZt := hadj _ _ hWZ
  rcases (show (g Y 0 < g X 0 ∧ g X 0 < g Z 0) ∨ (g Z 0 < g X 0 ∧ g X 0 < g Y 0) by omega) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have b1 := hblock Y X (Ne.symm hXY) he0 h1 q q (by omega) (by omega)
    have b2 := hblock X Z hXZ he0 h2 q q (by omega) (by omega)
    rw [hg Y q (by omega), hg X q (by omega)] at b1
    rw [hg X q (by omega), hg Z q (by omega)] at b2
    exact hconfV _ _ _ _ _ hU hWZ hUW hreg hUt le_rfl (by omega) b2.le
  · have b1 := hblock Z X (Ne.symm hXZ) he0 h1 q q (by omega) (by omega)
    have b2 := hblock X Y hXY he0 h2 q q (by omega) (by omega)
    rw [hg Z q (by omega), hg X q (by omega)] at b1
    rw [hg X q (by omega), hg Y q (by omega)] at b2
    exact hconfV _ _ _ _ _ hU hWY hUW hreg hUt le_rfl (by omega) b2.le

private theorem lex_lt {B P P' r r' : ℕ} (hP : P < P') (hr : r < B) :
    P * B + r < P' * B + r' := by
  have : (P + 1) * B ≤ P' * B := Nat.mul_le_mul_right _ hP
  rw [Nat.succ_mul] at this
  omega

private theorem lex_eq {B P P' r r' : ℕ} (hr : r < B) (hr' : r' < B)
    (h : P * B + r = P' * B + r') : P = P' ∧ r = r' := by
  rcases lt_trichotomy P P' with hP | rfl | hP
  · have := lex_lt (r' := r') hP hr; omega
  · exact ⟨rfl, by omega⟩
  · have := lex_lt (r' := r) hP hr'; omega

private theorem reg_E' {n : ℕ} {C : List Tri} (x : Fin (build n C).1) :
    (build n C).2.2.2.getD (x : ℕ) 0 = regV C.length ((E n C.length).symm x) := by
  have h := reg_E (n := n) (C := C) ((E n C.length).symm x)
  have h2 : ((E n C.length ((E n C.length).symm x) : Fin (size n C.length)) : ℕ) = (x : ℕ) :=
    congrArg Fin.val ((E n C.length).apply_symm_apply x)
  rw [h2] at h
  exact h

private theorem feasible_of_outside {n : ℕ} {C : List Tri} (hC : Good n C) (p : ℕ → ℕ)
    (hp : ∀ c ∈ C, outside p c) : FeasibleRegisterAssignmentFeasible (build n C) := by
  have hC' : ∀ q (h : q < C.length), C[q].1 < n ∧ C[q].2.1 < n ∧ C[q].2.2 < n ∧
      C[q].1 ≠ C[q].2.1 ∧ C[q].1 ≠ C[q].2.2 ∧ C[q].2.1 ≠ C[q].2.2 :=
    fun q h => hC _ (List.getElem_mem h)
  let pp : ℕ → ℕ := fun e => p e * n + e
  have pp_lt : ∀ e e', e < n → p e < p e' → pp e < pp e' := fun e e' he h => lex_lt h he
  have pp_inj : ∀ e e', e < n → e' < n → pp e = pp e' → e = e' := fun e e' he he' h =>
    (lex_eq he he' h).2
  let B := 2 * C.length + 2
  let K : V n C.length → ℕ := fun a => match a with
    | .inl (e, j) => pp e * B + (2 * j + 1)
    | .inr (q, b) => (if (b : ℕ) = 0 then pp C[(q : ℕ)].1
        else min (pp C[(q : ℕ)].2.1) (pp C[(q : ℕ)].2.2)) * B + 2 * q
  have hKinj : Function.Injective K := by
    intro a b h
    rcases a with ⟨e, j⟩ | ⟨q, b0⟩ <;> rcases b with ⟨e', j'⟩ | ⟨q', b1⟩
    · have := j.isLt; have := j'.isLt
      obtain ⟨h1, h2⟩ := lex_eq (B := B) (by omega) (by omega) h
      have := pp_inj e e' e.isLt e'.isLt h1
      congr 2 <;> ext <;> omega
    · have := j.isLt; have := q'.isLt
      have := lex_eq (B := B) (by omega) (by omega) h; omega
    · have := q.isLt; have := j'.isLt
      have := lex_eq (B := B) (by omega) (by omega) h; omega
    · have := q.isLt; have := q'.isLt
      obtain ⟨h1, h2⟩ := lex_eq (B := B) (by omega) (by omega) h
      have hq : q = q' := Fin.ext (by omega)
      subst hq
      obtain ⟨hx, hy, hz, hxy, hxz, -⟩ := hC' q q.isLt
      have hb0 := b0.isLt; have hb1 := b1.isLt
      congr 2
      ext
      by_contra hne
      have hpx : pp C[(q : ℕ)].1 = min (pp C[(q : ℕ)].2.1) (pp C[(q : ℕ)].2.2) := by
        rcases (show (b0 : ℕ) = 0 ∧ (b1 : ℕ) = 1 ∨ (b0 : ℕ) = 1 ∧ (b1 : ℕ) = 0 by omega) with
          ⟨e0, e1⟩ | ⟨e0, e1⟩
        · simpa [e0, e1] using h1
        · simpa [e0, e1] using h1.symm
      rcases min_choice (pp C[(q : ℕ)].2.1) (pp C[(q : ℕ)].2.2) with hm | hm <;> rw [hm] at hpx
      · exact hxy (pp_inj _ _ hx hy hpx)
      · exact hxz (pp_inj _ _ hx hz hpx)
  have hregV : ∀ a b : V n C.length, a ≠ b → regV C.length a = regV C.length b →
      ((∃ c, adjV C c a) ∧ ∀ c, adjV C c a → K c ≤ K b) ∨
      ((∃ c, adjV C c b) ∧ ∀ c, adjV C c b → K c ≤ K a) := by
    -- two copies held in register `0`
    have hchain : ∀ (e e' : Fin n) (j j' : Fin (C.length + 1)), (j : ℕ) < C.length →
        (j' : ℕ) < C.length → (pp e < pp e' ∨ (e = e' ∧ (j : ℕ) < j')) →
        (∃ c, adjV C c (.inl (e, j))) ∧ ∀ c, adjV C c (.inl (e, j)) → K c ≤ K (.inl (e', j')) := by
      intro e e' j j' hj hj' hlt
      refine ⟨⟨.inl (e, ⟨j + 1, by omega⟩), rfl, rfl⟩, fun c hc => ?_⟩
      rcases c with ⟨e'', j''⟩ | ⟨q, b⟩
      · obtain ⟨rfl, hj''⟩ := hc
        change pp e'' * B + (2 * j'' + 1) ≤ pp e' * B + (2 * j' + 1)
        rcases hlt with hlt | ⟨rfl, hlt⟩
        · exact (lex_lt (r' := 2 * j' + 1) hlt (show 2 * (j'' : ℕ) + 1 < B by omega)).le
        · omega
      · exact hc.elim
    -- the two gadget vertices of one constraint
    have hgad : ∀ q : Fin C.length,
        ((∃ c, adjV C c (Sum.inr (q, 0) : V n C.length)) ∧
          ∀ c, adjV C c (Sum.inr (q, 0) : V n C.length) → K c ≤ K (.inr (q, 1))) ∨
        ((∃ c, adjV C c (Sum.inr (q, 1) : V n C.length)) ∧
          ∀ c, adjV C c (Sum.inr (q, 1) : V n C.length) → K c ≤ K (.inr (q, 0))) := by
      intro q
      obtain ⟨hx, hy, hz, hxy, hxz, hyz⟩ := hC' q q.isLt
      have hq := q.isLt
      rcases hp _ (List.getElem_mem q.isLt) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        refine ⟨⟨.inl (⟨_, hx⟩, ⟨q, by omega⟩), rfl, Or.inl ⟨rfl, rfl⟩⟩, fun c hc => ?_⟩
        rcases c with ⟨e, j⟩ | ⟨q', b⟩
        · obtain ⟨hj, ⟨-, he⟩ | ⟨hb, -⟩⟩ := hc
          · change pp e * B + (2 * j + 1) ≤
              (if ((1 : Fin 2) : ℕ) = 0 then pp C[(q : ℕ)].1
                else min (pp C[(q : ℕ)].2.1) (pp C[(q : ℕ)].2.2)) * B + 2 * q
            simp only [Fin.isValue, Fin.val_one, one_ne_zero, ite_false]
            rw [he]
            refine (lex_lt (lt_min (pp_lt _ _ hx h1) (pp_lt _ _ hx h2)) (by omega)).le
          · simp at hb
        · exact hc.elim
      · right
        refine ⟨⟨.inl (⟨_, hy⟩, ⟨q, by omega⟩), rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩, fun c hc => ?_⟩
        rcases c with ⟨e, j⟩ | ⟨q', b⟩
        · obtain ⟨hj, ⟨hb, -⟩ | ⟨-, he⟩⟩ := hc
          · simp at hb
          · change pp e * B + (2 * j + 1) ≤
              (if ((0 : Fin 2) : ℕ) = 0 then pp C[(q : ℕ)].1
                else min (pp C[(q : ℕ)].2.1) (pp C[(q : ℕ)].2.2)) * B + 2 * q
            simp only [Fin.isValue, Fin.val_zero, ite_true]
            have hlt : pp e < pp C[(q : ℕ)].1 := by
              rcases he with he | he <;> rw [he]
              · exact pp_lt _ _ hy h1
              · exact pp_lt _ _ hz h2
            exact (lex_lt hlt (by omega)).le
        · exact hc.elim
    intro a b hab hr
    rcases a with ⟨e, j⟩ | ⟨q, b0⟩ <;> rcases b with ⟨e', j'⟩ | ⟨q', b1⟩
    · have := j.isLt; have := j'.isLt
      simp only [regV] at hr
      by_cases hj : (j : ℕ) < C.length <;> by_cases hj' : (j' : ℕ) < C.length <;>
        simp only [hj, hj', ite_true, ite_false] at hr
      · rcases lt_trichotomy (pp e) (pp e') with h | h | h
        · exact Or.inl (hchain e e' j j' hj hj' (Or.inl h))
        · have he := pp_inj _ _ e.isLt e'.isLt h
          have he' : e = e' := Fin.ext he
          subst he'
          have : (j : ℕ) ≠ j' := fun h => hab (by rw [Fin.ext h])
          rcases lt_or_gt_of_ne this with h | h
          · exact Or.inl (hchain e e j j' hj hj' (Or.inr ⟨rfl, h⟩))
          · exact Or.inr (hchain e e j' j hj' hj (Or.inr ⟨rfl, h⟩))
        · exact Or.inr (hchain e' e j' j hj' hj (Or.inl h))
      · omega
      · omega
      · exfalso; apply hab
        have : e = e' := Fin.ext (by omega)
        have : j = j' := Fin.ext (by omega)
        subst_vars; rfl
    · have := q'.isLt; simp only [regV] at hr; split_ifs at hr <;> omega
    · have := q.isLt; simp only [regV] at hr; split_ifs at hr <;> omega
    · simp only [regV] at hr
      have hq : q = q' := Fin.ext (by omega)
      subst hq
      have hb : b0 ≠ b1 := fun h => hab (by rw [h])
      rcases (show b0 = 0 ∧ b1 = 1 ∨ b0 = 1 ∧ b1 = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hgad q
      · exact (hgad q).symm
  refine feasible_of_key _ (fun x => K ((E n C.length).symm x))
    (fun x y h => (E n C.length).symm.injective (hKinj h)) ?_ ?_ ?_
  · intro x y hxy
    have h := (adj_iff' hC x y).mp hxy
    revert h
    rcases (E n C.length).symm x with ⟨e, j⟩ | ⟨q, b⟩ <;>
      rcases (E n C.length).symm y with ⟨e', j'⟩ | ⟨q', b'⟩
    · rintro ⟨rfl, hj⟩
      change pp e * B + (2 * j' + 1) < pp e * B + (2 * j + 1)
      omega
    · rintro ⟨hj, ⟨hb, he⟩ | ⟨hb, he⟩⟩
      · change (if (b' : ℕ) = 0 then pp C[(q' : ℕ)].1
            else min (pp C[(q' : ℕ)].2.1) (pp C[(q' : ℕ)].2.2)) * B + 2 * q' <
              pp e * B + (2 * j + 1)
        rw [ite_eq_left hb, ← he]; omega
      · change (if (b' : ℕ) = 0 then pp C[(q' : ℕ)].1
            else min (pp C[(q' : ℕ)].2.1) (pp C[(q' : ℕ)].2.2)) * B + 2 * q' <
              pp e * B + (2 * j + 1)
        rw [ite_eq_right (by omega)]
        have hm : min (pp C[(q' : ℕ)].2.1) (pp C[(q' : ℕ)].2.2) ≤ pp e := by
          rcases he with he | he <;> rw [← he]
          · exact min_le_left _ _
          · exact min_le_right _ _
        have := Nat.mul_le_mul_right B hm
        omega
    · intro h; exact h.elim
    · intro h; exact h.elim
  · intro x y hne hr
    rw [reg_E', reg_E'] at hr
    have hne' : (E n C.length).symm x ≠ (E n C.length).symm y := fun h =>
      hne ((E n C.length).symm.injective h)
    have tr : ∀ z, (∃ c, (Graph (toRegisterSufficiency (build n C))).Adj c z) ↔
        ∃ c, adjV C c ((E n C.length).symm z) := fun z =>
      ⟨fun ⟨c, hc⟩ => ⟨_, (adj_iff' hC c z).mp hc⟩,
        fun ⟨c, hc⟩ => ⟨E n C.length c, (adj_iff' hC _ z).mpr (by simpa using hc)⟩⟩
    rcases hregV _ _ hne' hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(tr x).mpr h1, fun c hc => h2 _ ((adj_iff' hC c x).mp hc)⟩
    · exact Or.inr ⟨(tr y).mpr h1, fun c hc => h2 _ ((adj_iff' hC c y).mp hc)⟩
  · intro x
    rw [reg_E']
    rcases (E n C.length).symm x with ⟨e, j⟩ | ⟨q, b⟩
    · have := e.isLt; simp only [regV]; split_ifs <;> simp [build]
    · have := q.isLt; simp only [regV, build]; omega

private theorem build_iff {n : ℕ} {C : List Tri} (hC : Good n C) :
    (WellFormed (build n C) ∧ FeasibleRegisterAssignmentFeasible (build n C)) ↔
      ∃ p : ℕ → ℕ, ∀ c ∈ C, outside p c :=
  ⟨fun h => outside_of_feasible hC h.2, fun ⟨p, hp⟩ => ⟨build_wf hC, feasible_of_outside hC p hp⟩⟩

/-! ### From BETWEENNESS -/

open Betweenness (BetweennessInstance BetweennessFeasible betweennessDec)

private def betw (p : ℕ → ℕ) (t : Tri) : Prop :=
  (p t.1 < p t.2.1 ∧ p t.2.1 < p t.2.2) ∨ (p t.2.2 < p t.2.1 ∧ p t.2.1 < p t.1)

/-- The elements named by the triples, in order, with repetitions. -/
private def elems (T : List Tri) : List ℕ := T.flatMap fun t => [t.1, t.2.1, t.2.2]

/-- Each element is replaced by the position of its first occurrence in `elems T`. -/
private def relabel (T : List Tri) : List Tri :=
  T.map fun t => ((elems T).idxOf t.1, (elems T).idxOf t.2.1, (elems T).idxOf t.2.2)

/-- The triple `(a, b, c)` gives the constraints `(a, b, c)` and `(c, a, b)`. -/
private def constraints (T : List Tri) : List Tri :=
  T.flatMap fun t => [t, (t.2.2, t.1, t.2.1)]

/-- For `i = (n, T)`: the test that every triple of `T` names three pairwise distinct elements
below `n`. -/
private def good (i : BetweennessInstance) : Bool :=
  (i.2.flatMap fun t => if decide (t.1 < i.1) && decide (t.2.1 < i.1) && decide (t.2.2 < i.1) &&
    !decide (t.1 = t.2.1) && !decide (t.1 = t.2.2) && !decide (t.2.1 = t.2.2) then [] else [0]
  ).isEmpty

/-- A malformed instance: its bound is `0`. -/
private def reject : FeasibleRegisterAssignmentInstance := (0, [], 0, [])

/-- The map from BETWEENNESS instances. -/
private def convert (i : BetweennessInstance) : FeasibleRegisterAssignmentInstance :=
  if good i then build (elems i.2).length (constraints (relabel i.2)) else reject

private theorem good_iff (i : BetweennessInstance) : good i = true ↔ Betweenness.WellFormed i := by
  simp only [good, List.isEmpty_iff, List.flatMap_eq_nil_iff, Betweenness.WellFormed]
  refine forall₂_congr fun t _ => ?_
  split_ifs with h <;> simp_all

private theorem reject_not_wf : ¬ WellFormed reject := by
  rintro ⟨⟨⟨-, -, -, h⟩, -⟩, -⟩
  simp [reject, toRegisterSufficiency] at h

private theorem feasible_iff {n : ℕ} {T : List Tri} (hw : Betweenness.WellFormed (n, T)) :
    BetweennessFeasible (n, T) ↔ ∃ p : ℕ → ℕ, ∀ t ∈ T, betw p t := by
  constructor
  · rintro ⟨ord, -, h⟩
    exact ⟨fun x => ord.idxOf x, fun t ht => h t ht⟩
  · rintro ⟨p, hp⟩
    let l := (List.range n).mergeSort fun i j => decide (p i ≤ p j)
    have hperm : l.Perm (List.range n) := List.mergeSort_perm _ _
    have hs : l.Pairwise (fun i j => p i ≤ p j) := by
      have h := List.pairwise_mergeSort (le := fun i j => decide (p i ≤ p j))
        (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (List.range n)
      exact h.imp fun hij => of_decide_eq_true hij
    have lt : ∀ a b, a < n → b < n → p a < p b → l.idxOf a < l.idxOf b := by
      intro a b ha hb hab
      have ia := List.idxOf_lt_length_of_mem (hperm.mem_iff.mpr (List.mem_range.mpr ha))
      have ib := List.idxOf_lt_length_of_mem (hperm.mem_iff.mpr (List.mem_range.mpr hb))
      by_contra! he
      have hh : p l[l.idxOf b] ≤ p l[l.idxOf a] := by
        rcases he.eq_or_lt with eq | lt
        · simp [eq]
        · exact List.pairwise_iff_getElem.mp hs _ _ ib ia lt
      rw [List.getElem_idxOf, List.getElem_idxOf] at hh
      omega
    refine ⟨l, hperm, fun t ht => ?_⟩
    obtain ⟨a, b, c, -⟩ := hw t ht
    exact (hp t ht).imp (fun q => ⟨lt _ _ a b q.1, lt _ _ b c q.2⟩)
      (fun q => ⟨lt _ _ c b q.1, lt _ _ b a q.2⟩)

private theorem mem_elems {T : List Tri} {t : Tri} (ht : t ∈ T) :
    t.1 ∈ elems T ∧ t.2.1 ∈ elems T ∧ t.2.2 ∈ elems T := by
  simp only [elems, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr (Or.inl rfl)⟩, ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩

private theorem betw_relabel (T : List Tri) :
    (∃ p : ℕ → ℕ, ∀ t ∈ T, betw p t) ↔ ∃ p : ℕ → ℕ, ∀ t ∈ relabel T, betw p t := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨fun k => p ((elems T).getD k 0), fun t ht => ?_⟩
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    have back : ∀ a ∈ elems T, (elems T).getD ((elems T).idxOf a) 0 = a := fun a ha => by
      rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem ha), List.getElem_idxOf]
    obtain ⟨h1, h2, h3⟩ := mem_elems ht0
    have := hp t0 ht0
    simp only [betw] at this ⊢
    rw [back _ h1, back _ h2, back _ h3]
    exact this
  · rintro ⟨p, hp⟩
    exact ⟨fun e => p ((elems T).idxOf e), fun t ht => hp _ (List.mem_map.mpr ⟨t, ht, rfl⟩)⟩

private theorem betw_constraints (p : ℕ → ℕ) (T : List Tri) :
    (∀ t ∈ T, betw p t) ↔ ∀ c ∈ constraints T, outside p c := by
  simp only [constraints, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro h c ⟨t, ht, hc⟩
    have := h t ht
    rcases hc with rfl | rfl <;> simp only [betw, outside] at * <;> omega
  · intro h t ht
    have h1 := h t ⟨t, ht, Or.inl rfl⟩
    have h2 := h _ ⟨t, ht, Or.inr rfl⟩
    simp only [betw, outside] at *
    omega

private theorem good_constraints {n : ℕ} {T : List Tri} (hw : Betweenness.WellFormed (n, T)) :
    Good (elems T).length (constraints (relabel T)) := by
  intro c hc
  simp only [constraints, relabel, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  obtain ⟨_, ⟨t, ht, rfl⟩, hc⟩ := hc
  obtain ⟨-, -, -, hab, hac, hbc⟩ := hw t ht
  obtain ⟨h1, h2, h3⟩ := mem_elems ht
  have l1 := List.idxOf_lt_length_of_mem h1
  have l2 := List.idxOf_lt_length_of_mem h2
  have l3 := List.idxOf_lt_length_of_mem h3
  have i12 : (elems T).idxOf t.1 ≠ (elems T).idxOf t.2.1 := fun h => hab ((List.idxOf_inj h1).mp h)
  have i13 : (elems T).idxOf t.1 ≠ (elems T).idxOf t.2.2 := fun h => hac ((List.idxOf_inj h1).mp h)
  have i23 : (elems T).idxOf t.2.1 ≠ (elems T).idxOf t.2.2 :=
    fun h => hbc ((List.idxOf_inj h2).mp h)
  rcases hc with rfl | rfl
  · exact ⟨l1, l2, l3, i12, i13, i23⟩
  · exact ⟨l3, l1, l2, Ne.symm i13, Ne.symm i23, i12⟩

private theorem convert_correct (i : BetweennessInstance) :
    (Betweenness.WellFormed i ∧ BetweennessFeasible i) ↔
      (WellFormed (convert i) ∧ FeasibleRegisterAssignmentFeasible (convert i)) := by
  obtain ⟨n, T⟩ := i
  by_cases hg : good (n, T) = true
  · have hw := (good_iff _).mp hg
    simp only [convert, hg, ite_true]
    rw [build_iff (good_constraints hw), feasible_iff hw, betw_relabel]
    simp only [hw, true_and, betw_constraints]
  · have hw : ¬ Betweenness.WellFormed (n, T) := fun h => hg ((good_iff _).mpr h)
    simp only [convert, hg, Bool.false_eq_true, ite_false]
    exact ⟨fun h => absurd h.1 hw, fun h => absurd h.1 reject_not_wf⟩

/-! ### Polynomial time -/

section Poly

open PolyRaw (pair fst snd const natAdd natMul natSub natDiv listMap listFlatMap)

variable {α : Type} [BitstringEncoding α]

/-- A list of length `size n C.length`. -/
private def pad (n : ℕ) (C : List Tri) : List ℕ :=
  (List.range n).flatMap (fun _ => 0 :: C.map fun _ => 0) ++ (C ++ C).map fun _ => 0

private theorem length_pad (n : ℕ) (C : List Tri) : (pad n C).length = size n C.length := by
  have h : ∀ m, ((List.range m).flatMap (fun _ => 0 :: C.map fun _ => 0)).length =
      m * (C.length + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp [Nat.succ_mul]
  simp only [pad, List.length_append, h, List.length_map, size]
  omega

private theorem polyCp {M e j : α → ℕ} (hM : PolyRaw M) (he : PolyRaw e) (hj : PolyRaw j) :
    PolyRaw fun a => cp (M a) (e a) (j a) :=
  natAdd hj (natMul (natAdd hM (const 1)) he)

private theorem polyLf {n M q : α → ℕ} (b : ℕ) (hn : PolyRaw n) (hM : PolyRaw M)
    (hq : PolyRaw q) : PolyRaw fun a => lf (n a) (M a) (q a) b :=
  natAdd (natMul hn (natAdd hM (const 1))) (natAdd (const b) (natMul (const 2) hq))

private theorem polyChain {n M : α → ℕ} (hM : PolyRaw M)
    (hrn : PolyRaw fun a => List.range (n a)) (hrM : PolyRaw fun a => List.range (M a)) :
    PolyRaw fun a => chainArcs (n a) (M a) := by
  have hM' : PolyRaw fun q : (α × ℕ) × ℕ => M q.1.1 := (fst.comp fst).comp hM
  have he' : PolyRaw fun q : (α × ℕ) × ℕ => q.1.2 := fst.comp snd
  have inner : PolyRaw fun p : α × ℕ =>
      (List.range (M p.1)).map fun j => (cp (M p.1) p.2 (j + 1), cp (M p.1) p.2 j) :=
    listMap (h := fun p : α × ℕ => List.range (M p.1))
      (f := fun p j => (cp (M p.1) p.2 (j + 1), cp (M p.1) p.2 j)) (fst.comp hrM)
      (pair (polyCp hM' he' (snd.comp PolyRaw.succ)) (polyCp hM' he' snd))
  exact listFlatMap (h := fun a => List.range (n a))
    (f := fun a e => (List.range (M a)).map fun j => (cp (M a) e (j + 1), cp (M a) e j)) hrn inner

private theorem polyGadget {n : α → ℕ} {C : α → List Tri} (hn : PolyRaw n) (hC : PolyRaw C) :
    PolyRaw fun a => gadgetArcs (n a) (C a) := by
  have hM : PolyRaw fun p : α × (Tri × ℕ) => (C p.1).length := fst.comp (hC.comp PolyRaw.length)
  have hn' : PolyRaw fun p : α × (Tri × ℕ) => n p.1 := fst.comp hn
  have hq : PolyRaw fun p : α × (Tri × ℕ) => p.2.2 := snd.comp snd
  have hx : PolyRaw fun p : α × (Tri × ℕ) => p.2.1.1 := (snd.comp fst).comp fst
  have hy : PolyRaw fun p : α × (Tri × ℕ) => p.2.1.2.1 := ((snd.comp fst).comp snd).comp fst
  have hz : PolyRaw fun p : α × (Tri × ℕ) => p.2.1.2.2 := ((snd.comp fst).comp snd).comp snd
  exact listFlatMap (h := fun a => (C a).zipIdx)
    (f := fun a cq => [(cp (C a).length cq.1.1 cq.2, lf (n a) (C a).length cq.2 0),
      (cp (C a).length cq.1.2.1 cq.2, lf (n a) (C a).length cq.2 1),
      (cp (C a).length cq.1.2.2 cq.2, lf (n a) (C a).length cq.2 1)])
    (hC.comp PolyRaw.zipIdx)
    (PolyRaw.cons (pair (polyCp hM hx hq) (polyLf 0 hn' hM hq))
      (PolyRaw.cons (pair (polyCp hM hy hq) (polyLf 1 hn' hM hq))
        (PolyRaw.singleton (pair (polyCp hM hz hq) (polyLf 1 hn' hM hq)))))

private theorem polyRegOf {n M v : α → ℕ} (hn : PolyRaw n) (hM : PolyRaw M) (hv : PolyRaw v) :
    PolyRaw fun a => regOf (n a) (M a) (v a) := by
  have hM1 := natAdd hM (const 1)
  have hb := natMul hn hM1
  have hd := natDiv hv hM1
  have h := PolyRaw.ite ((pair hv hb).comp PolyRaw.natLt)
    (PolyRaw.ite ((pair (natSub hv (natMul hM1 hd)) hM).comp PolyRaw.natLt) (const 0)
      (natAdd (natAdd (const 1) hM) hd))
    (natAdd (const 1) (natDiv (natSub hv hb) (const 2)))
  exact h.congr fun a => by simp [regOf]

private theorem polyBuild {n : α → ℕ} {C : α → List Tri} (hn : PolyRaw n) (hC : PolyRaw C)
    (hrn : PolyRaw fun a => List.range (n a)) : PolyRaw fun a => build (n a) (C a) := by
  have hM : PolyRaw fun a => (C a).length := hC.comp PolyRaw.length
  have hrM : PolyRaw fun a => List.range (C a).length := hC.comp PolyRaw.rangeLength
  have hsize : PolyRaw fun a => size (n a) (C a).length :=
    natAdd (natMul hn (natAdd hM (const 1))) (natMul hM (const 2))
  have hpad : PolyRaw fun a => pad (n a) (C a) := by
    have h0 : PolyRaw fun p : α × ℕ => 0 :: (C p.1).map fun _ => 0 :=
      PolyRaw.cons (const 0) (listMap (h := fun p : α × ℕ => C p.1) (f := fun _ _ => 0)
        (fst.comp hC) (const 0))
    exact PolyRaw.append (listFlatMap (h := fun a => List.range (n a))
      (f := fun a _ => 0 :: (C a).map fun _ => 0) hrn h0)
      (listMap (h := fun a => C a ++ C a) (f := fun _ _ => 0) (PolyRaw.append hC hC) (const 0))
  have hrs : PolyRaw fun a => List.range (size (n a) (C a).length) :=
    (hpad.comp PolyRaw.rangeLength).congr fun a => by rw [length_pad]
  have hregs : PolyRaw fun a => (List.range (size (n a) (C a).length)).map
      (regOf (n a) (C a).length) :=
    listMap (h := fun a => List.range (size (n a) (C a).length))
      (f := fun a v => regOf (n a) (C a).length v) hrs
      (polyRegOf (fst.comp hn) (fst.comp hM) snd)
  exact pair hsize (pair (PolyRaw.append (polyChain hM hrn hrM) (polyGadget hn hC))
    (pair (natAdd (natAdd (const 1) hM) hn) hregs))

private theorem polyElems : PolyRaw fun i : BetweennessInstance => elems i.2 := by
  have h : PolyRaw fun p : BetweennessInstance × Tri => [p.2.1, p.2.2.1, p.2.2.2] :=
    PolyRaw.cons (snd.comp fst) (PolyRaw.cons ((snd.comp snd).comp fst)
      (PolyRaw.singleton ((snd.comp snd).comp snd)))
  exact listFlatMap (h := fun i : BetweennessInstance => i.2)
    (f := fun _ t => [t.1, t.2.1, t.2.2]) snd h

private theorem polyRelabel : PolyRaw fun i : BetweennessInstance => relabel i.2 := by
  have he : PolyRaw fun p : BetweennessInstance × Tri => elems p.1.2 := fst.comp polyElems
  have hidx : ∀ {g : BetweennessInstance × Tri → ℕ}, PolyRaw g →
      PolyRaw fun p => (elems p.1.2).idxOf (g p) := fun hg => (pair he hg).comp PolyRaw.idxOf
  exact listMap (h := fun i : BetweennessInstance => i.2)
    (f := fun i t => ((elems i.2).idxOf t.1, (elems i.2).idxOf t.2.1, (elems i.2).idxOf t.2.2))
    snd (pair (hidx (snd.comp fst)) (pair (hidx ((snd.comp snd).comp fst))
      (hidx ((snd.comp snd).comp snd))))

private theorem polyConstraints :
    PolyRaw fun i : BetweennessInstance => constraints (relabel i.2) :=
  listFlatMap (h := fun i : BetweennessInstance => relabel i.2)
    (f := fun _ t => [t, (t.2.2, t.1, t.2.1)]) polyRelabel
    (PolyRaw.cons snd (PolyRaw.singleton (pair ((snd.comp snd).comp snd)
      (pair (snd.comp fst) ((snd.comp snd).comp fst)))))

private theorem polyGood : PolyRaw good := by
  have lt' : ∀ {f g : BetweennessInstance × Tri → ℕ}, PolyRaw f → PolyRaw g →
      PolyRaw fun p => decide (f p < g p) := fun hf hg => (pair hf hg).comp PolyRaw.natLt
  have ne' : ∀ {f g : BetweennessInstance × Tri → ℕ}, PolyRaw f → PolyRaw g →
      PolyRaw fun p => !decide (f p = g p) := fun hf hg =>
    PolyRaw.boolOp (fun x _ => !x) ((pair hf hg).comp PolyRaw.natEq)
      ((pair hf hg).comp PolyRaw.natEq)
  have hn : PolyRaw fun p : BetweennessInstance × Tri => p.1.1 := fst.comp fst
  have ha : PolyRaw fun p : BetweennessInstance × Tri => p.2.1 := snd.comp fst
  have hb : PolyRaw fun p : BetweennessInstance × Tri => p.2.2.1 := (snd.comp snd).comp fst
  have hc : PolyRaw fun p : BetweennessInstance × Tri => p.2.2.2 := (snd.comp snd).comp snd
  have hcond := PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·)
    (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) (lt' ha hn) (lt' hb hn)) (lt' hc hn))
      (ne' ha hb)) (ne' ha hc)) (ne' hb hc)
  have hl := listFlatMap (h := fun i : BetweennessInstance => i.2)
    (f := fun i t => if decide (t.1 < i.1) && decide (t.2.1 < i.1) && decide (t.2.2 < i.1) &&
      !decide (t.1 = t.2.1) && !decide (t.1 = t.2.2) && !decide (t.2.1 = t.2.2) then []
      else [0]) snd (PolyRaw.ite hcond PolyRaw.nil (PolyRaw.singleton (const 0)))
  exact PolyRaw.isNil hl

private theorem polyConvert : PolyRaw convert :=
  PolyRaw.ite polyGood (polyBuild (polyElems.comp PolyRaw.length) polyConstraints
    (polyElems.comp PolyRaw.rangeLength)) (const reject)

end Poly

/-- **SAT reduces to FEASIBLE REGISTER ASSIGNMENT for out-degree at most 2.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [PO2]; Sethi (1975). -/
public theorem satDec_polyManyOneRed_feasibleRegisterAssignmentOutDegreeAtMostTwo :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feasibleRegisterAssignmentOutDegreeAtMostTwoDec := by
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_prod
    polyCanonical_nat (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
  have hd := polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_prod
    polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have h := PolyRaw.decodeElim hc hd polyConvert reject
  refine Betweenness.satDec_polyManyOneRed_betweenness.trans
    ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  have dec_iff (j : FeasibleRegisterAssignmentInstance) :
      feasibleRegisterAssignmentOutDegreeAtMostTwoDec (bitEncode j) = true ↔
        WellFormed j ∧ FeasibleRegisterAssignmentFeasible j := by
    simp [feasibleRegisterAssignmentOutDegreeAtMostTwoDec]
  rw [Bool.eq_iff_iff, Function.comp_apply, dec_iff]
  unfold betweennessDec
  cases hx : bitDecode (α := BetweennessInstance) x with
  | none => simp [reject_not_wf]
  | some i =>
    simp only [Option.elim_some, decide_eq_true_eq]
    exact convert_correct i

end MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwo
