/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A 13-graph refuting Steffen's circular flow conjecture

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0,
record `UM-00003136`, `OPG-59997`), CC BY 4.0. Original problem: E. Steffen,
*Circular flow numbers of r-graphs*, Open Problem Garden, node 59997 (not read; unverified),
http://www.openproblemgarden.org/op/circular_flow_numbers_of_r_graphs.

The counterexample adapts the wheel in `MathlibExt.Combinatorics.JaegerModularOrientation`
by omitting the direct rim edges. It is a finite loopless 13-regular multigraph with at
least 13 edges leaving each odd vertex set, but it has no nowhere-zero real `r`-flow for
`r ≤ 82 / 35`. This refutes the conjecture at `t = 6`.

## References

* [M. Han, J. Li, Y. Wu and C.-Q. Zhang, *Counterexamples to Jaeger's circular flow conjecture*
  (§3, pp. 4–7)][han2018counterexamples] (not read; unverified), via the wheel formalisation above.
* [D. Mattiolo and E. Steffen, *Edge colorings and circular flows on regular graphs*
  (§1, Conjecture 1.5 and Corollary 3.5)][mattiolo2022edge] (not read; unverified).
-/

namespace MathlibExt.GraphTheory.CircularFlowOddRegularGraphsOpenGardenProblem59997Wanted

open SimpleGraph

public section

/-- The number `|∂(X)|` of edges of the multigraph `M` with exactly one end in `X`, as a
`Set.ncard`: it is `0` when infinitely many edges cross `X`. -/
@[expose] noncomputable def cutSize {V E : Type} (M : EdgeIndexedMultigraph V E) (X : Set V) : ℕ :=
  {e | ∃ u ∈ M.ends e, ∃ w ∈ M.ends e, u ∈ X ∧ w ∉ X}.ncard

/-- `M` is an `r`-graph: `r`-regular, with `|∂(X)| ≥ r` for every finite vertex set `X` of odd
size. Degrees (`M.degree v`) and cut sizes (`cutSize M X`) are natural cardinalities
(`Set.ncard`), so they are `0` when infinite. -/
@[expose] def IsRGraph {V E : Type} (M : EdgeIndexedMultigraph V E) (r : ℕ) : Prop :=
  (∀ v, M.degree v = r) ∧ ∀ X : Finset V, Odd X.card → r ≤ cutSize M X

open Classical in
/-- A nowhere-zero `r`-flow on `M`: an orientation, given by the head `head e ∈ ends e` of each
edge, and values `φ e` with `1 ≤ |φ e| ≤ r - 1` such that at every vertex the values on entering
edges and on leaving edges have the same sum. -/
@[expose] def HasNowhereZeroFlow {V E : Type} [Fintype E]
    (M : EdgeIndexedMultigraph V E) (r : ℝ) : Prop :=
  ∃ (head : E → V) (φ : E → ℝ), (∀ e, head e ∈ M.ends e) ∧ (∀ e, 1 ≤ |φ e| ∧ |φ e| ≤ r - 1) ∧
    ∀ v, (∑ e, if head e = v then φ e else 0) =
      ∑ e, if v ∈ M.ends e ∧ head e ≠ v then φ e else 0

/-- **Steffen's conjecture on circular flow numbers of $(2t+1)$-graphs.** Consider any natural
number $t > 1$ and a finite loopless multigraph, allowing parallel edges, of degree $2t+1$ at
every vertex. Suppose each set of an odd number of vertices has at least $2t+1$ edges to its
complement. Call a real $r$ admissible if one can orient the edges and assign real values of
absolute value between $1$ and $r-1$ inclusive, with equal incoming and outgoing sums at
every vertex. The conjecture asserts that the admissible set is nonempty and that its infimum
is at most $2+2/t$. With no edges all real parameters are admissible and the totalised real
infimum is $0$.

Source: E. Steffen, *Circular flow numbers of r-graphs*, Open Problem Garden, node 59997
(not read; unverified), http://www.openproblemgarden.org/op/circular_flow_numbers_of_r_graphs.
-/
@[expose] def circularFlowOddRegularGraphs : Prop :=
  ∀ (t : ℕ), 1 < t → ∀ (V E : Type) [Fintype V] [Fintype E] (M : EdgeIndexedMultigraph V E),
    IsRGraph M (2 * t + 1) →
      {r : ℝ | HasNowhereZeroFlow M r}.Nonempty ∧
        sInf {r : ℝ | HasNowhereZeroFlow M r} ≤ 2 + 2 / (t : ℝ)

end

/-! ### Counting cuts in the wheel -/

open Finset

private abbrev Rim := ZMod 13
private abbrev Core := Fin 12
private abbrev Vertex := Unit ⊕ Rim ⊕ (Rim × Core)
private abbrev Pair := {p : Core × Core // p.1 < p.2}
private abbrev Link := Pair ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 6 ⊕ Fin 6
private abbrev Edge := Rim ⊕ (Rim × Link)

private def hub : Vertex := .inl ()
private def rim (i : Rim) : Vertex := .inr (.inl i)
private def inside (i : Rim) (v : Core) : Vertex := .inr (.inr (i, v))
private def first (j : Fin 3) : Core := (j.castAdd 3).castAdd 6
private def second (j : Fin 3) : Core := (Fin.natAdd 3 j).castAdd 6
private def last (j : Fin 6) : Core := Fin.natAdd 6 j

-- A complete graph with an extra triangle on each of two disjoint triples. Each of the
-- six remaining vertices is joined to both rim vertices.
private def ends : Edge → Vertex × Vertex
  | .inl i => (hub, rim i)
  | .inr (i, .inl p) => (inside i p.val.1, inside i p.val.2)
  | .inr (i, .inr (.inl j)) => (inside i (first j), inside i (first (j + 1)))
  | .inr (i, .inr (.inr (.inl j))) => (inside i (second j), inside i (second (j + 1)))
  | .inr (i, .inr (.inr (.inr (.inl j)))) => (inside i (last j), rim i)
  | .inr (i, .inr (.inr (.inr (.inr j)))) => (inside i (last j), rim (i + 1))

private lemma distinct (e : Edge) : (ends e).1 ≠ (ends e).2 := by
  rcases e with i | ⟨i, p | j | j | j | j⟩
  · simp [ends, hub, rim]
  · simpa [ends, inside] using p.property.ne
  · simpa [ends, inside] using (show ∀ j, first j ≠ first (j + 1) by decide) j
  · simpa [ends, inside] using (show ∀ j, second j ≠ second (j + 1) by decide) j
  · simp [ends, inside, rim]
  · simp [ends, inside, rim]

private def wheel : EdgeIndexedMultigraph Vertex Edge where
  ends e := s((ends e).1, (ends e).2)
  loopless e v h := by
    rcases Sym2.eq_iff.mp h with h | h <;> exact distinct e (h.1.trans h.2.symm)

private def bit (x : Bool) : ℤ := if x then 1 else 0
private def jump (x y : Bool) : ℤ := if x = y then 0 else 1
private def countTrue {α : Type} [Fintype α] (b : α → Bool) : ℤ := ∑ x, bit (b x)
private def width (c : Vertex → Bool) : ℤ := ∑ e, jump (c (ends e).1) (c (ends e).2)

private lemma width_eq (c : Vertex → Bool) : width c = cutSize wheel {v | c v} := by
  classical
  rw [cutSize, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, ← sum_boole]
  apply sum_congr rfl
  intro e _
  simp only [wheel, Sym2.mem_iff, Set.mem_ofPred_eq, exists_eq_or_imp, exists_eq_left]
  cases c (ends e).1 <;> cases c (ends e).2 <;> simp [jump]

private lemma complete_width (b : Core → Bool) :
    (∑ p : Pair, jump (b p.val.1) (b p.val.2)) = countTrue b * (12 - countTrue b) := by
  let f (x y : Core) := if x < y then jump (b x) (b y) else 0
  have he : (∑ p : Pair, jump (b p.val.1) (b p.val.2)) = ∑ x, ∑ y, f x y := by
    rw [← Fintype.sum_prod_type (fun p : Core × Core ↦ f p.1 p.2)]
    let s := univ.filter fun p : Core × Core ↦ p.1 < p.2
    have hs (p : Core × Core) : p ∈ s ↔ p.1 < p.2 := by simp [s]
    rw [← sum_subtype s hs (fun p ↦ jump (b p.1) (b p.2))]
    exact sum_filter _ _
  have h (x y : Core) : f x y + f y x =
      bit (b x) * (1 - bit (b y)) + bit (b y) * (1 - bit (b x)) := by
    rcases lt_trichotomy x y with h | rfl | h
    · simp only [f, h, not_lt.mpr h.le, ↓reduceIte]
      cases b x <;> cases b y <;> decide
    · simp only [f, lt_self_iff_false, ↓reduceIte]
      cases b x <;> decide
    · simp only [f, h, not_lt.mpr h.le, ↓reduceIte]
      cases b x <;> cases b y <;> decide
  have ht := congrArg (fun g : Core → Core → ℤ ↦ ∑ x, ∑ y, g x y) (funext fun x ↦ funext (h x))
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at ht
  rw [sum_comm (f := fun x y ↦ f y x)] at ht
  rw [he, countTrue]
  linarith

private def triangle (b : Fin 3 → Bool) : ℤ := ∑ j, jump (b j) (b (j + 1))
private def cost (x y : Bool) (b : Core → Bool) : ℤ :=
  countTrue b * (12 - countTrue b) + triangle (b ∘ first) + triangle (b ∘ second) +
    (∑ j, jump (b (last j)) x) + ∑ j, jump (b (last j)) y

private lemma width_formula (c : Vertex → Bool) : width c =
    (∑ i, jump (c hub) (c (rim i))) +
      ∑ i, cost (c (rim i)) (c (rim (i + 1))) (c ∘ inside i) := by
  rw [width, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ ↦ ?_)
  simp only [Fintype.sum_sum_type, ends, cost, ← complete_width, triangle, Function.comp_apply,
    add_assoc]

private lemma count_bound {n : ℕ} (b : Fin n → Bool) :
    ∃ i : Fin (n + 1), countTrue b = i.val := by
  rw [countTrue, show bit = fun x ↦ if x then (1 : ℤ) else 0 from rfl, sum_boole]
  have h := card_filter_le univ (fun x ↦ b x = true)
  rw [card_univ, Fintype.card_fin] at h
  exact ⟨⟨_, Nat.lt_succ_of_le h⟩, rfl⟩

private lemma triangle_eq (b : Fin 3 → Bool) : triangle b = countTrue b * (3 - countTrue b) := by
  revert b
  decide +kernel

private lemma cost_bounds (x y : Bool) (b : Core → Bool) :
    6 * jump x y ≤ cost x y b ∧ (x ≠ y → cost x y b ≤ 46) ∧
    (x = y → countTrue b % 2 = 1 → 13 ≤ cost x y b) := by
  have hc : countTrue b = countTrue (b ∘ first) + countTrue (b ∘ second) +
      countTrue (b ∘ last) := by
    unfold countTrue
    rw [Fin.sum_univ_add (a := 6) (b := 6), Fin.sum_univ_add (a := 3) (b := 3)]
    rfl
  have ha (z : Bool) : (∑ j, jump (b (last j)) z) =
      if z then 6 - countTrue (b ∘ last) else countTrue (b ∘ last) := by
    cases z
    · have hv (k : Bool) : jump k false = bit k := by cases k <;> decide
      simp [hv, countTrue]
    · have hv (k : Bool) : jump k true = 1 - bit k := by cases k <;> decide
      simp [hv, sum_sub_distrib, countTrue]
  obtain ⟨i, hi⟩ := count_bound (b ∘ first)
  obtain ⟨j, hj⟩ := count_bound (b ∘ second)
  obtain ⟨k, hk⟩ := count_bound (b ∘ last)
  rw [cost, triangle_eq, triangle_eq, ha, ha, hc, hi, hj, hk]
  clear hi hj hk
  revert i j k x y
  decide +kernel

private lemma cost_const (x z : Bool) : cost x x (fun _ ↦ z) = 12 * jump x z := by
  cases x <;> cases z <;> decide +kernel

private def changes (q : Rim → Bool) := ∑ i, jump (q i) (q (i + 1))

private lemma shift (f : Rim → ℤ) : (∑ i, f (i + 1)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight 1) f

private lemma jumps (q : Rim → Bool) (z : Bool) :
    (∀ i, q i = z) ∨ 13 ≤ (∑ i, jump z (q i)) + 6 * changes q := by
  by_cases h : ∀ i, q i = q (i + 1)
  · have hq (i : Rim) : q i = q 0 := by
      have hn (n : ℕ) : q (n : Rim) = q 0 := by
        induction n with
        | zero => simp
        | succ n ih => rw [Nat.cast_succ, ← h, ih]
      simpa using hn i.val
    by_cases he : q 0 = z
    · exact .inl fun i ↦ (hq i).trans he
    · right
      simp [changes, hq, jump, Ne.symm he, ZMod.card]
  push Not at h
  obtain ⟨i, hi⟩ := h
  right
  have hs : 1 ≤ ∑ i, jump z (q i) := by
    obtain ⟨j, hj⟩ : ∃ j, z ≠ q j := by
      by_contra! hn
      exact hi ((hn i).symm.trans (hn _))
    have hle := single_le_sum (f := fun j ↦ jump z (q j))
      (fun j _ ↦ by unfold jump; split <;> decide) (mem_univ j)
    simpa [jump, hj] using hle
  have ht : 2 ≤ changes q := by
    let f (j : Rim) := bit (q j) - bit (q (j + 1))
    have hf : ∑ j, f j = 0 := by
      unfold f
      rw [sum_sub_distrib, shift (fun j ↦ bit (q j)), sub_self]
    have ha (a b : Bool) : 0 ≤ jump a b + (bit a - bit b) ∧
        0 ≤ jump a b - (bit a - bit b) := by cases a <;> cases b <;> decide
    have hp := single_le_sum (f := fun j ↦ jump (q j) (q (j + 1)) + f j)
      (fun j _ ↦ (ha _ _).1) (mem_univ i)
    have hm := single_le_sum (f := fun j ↦ jump (q j) (q (j + 1)) - f j)
      (fun j _ ↦ (ha _ _).2) (mem_univ i)
    rw [sum_add_distrib, hf, add_zero] at hp
    rw [sum_sub_distrib, hf, sub_zero] at hm
    have hv : f i = 1 ∨ f i = -1 := by
      unfold f
      cases h₁ : q i <;> cases h₂ : q (i + 1) <;> simp_all [bit]
    rw [show jump (q i) (q (i + 1)) = 1 by simp [jump, hi]] at hp hm
    unfold changes
    omega
  omega

private lemma vertex_sum (f : Vertex → ℤ) : (∑ v, f v) = f hub +
    ((∑ i, f (rim i)) + ∑ i, ∑ v, f (inside i v)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

private lemma odd_cut (X : Finset Vertex) (ho : Odd X.card) : 13 ≤ cutSize wheel X := by
  let c (v : Vertex) := decide (v ∈ X)
  have he : {v | c v} = (X : Set Vertex) := by ext; simp [c]
  suffices 13 ≤ width c by rw [width_eq, he] at this; omega
  rw [width_formula]
  rcases jumps (fun i ↦ c (rim i)) (c hub) with h | h
  · have hc : (X.card : ℤ) = bit (c hub) +
        ((∑ _i : Rim, bit (c hub)) + ∑ i, countTrue (c ∘ inside i)) := by
      have ht : (X.card : ℤ) = ∑ v, bit (c v) := by simp [bit, c]
      rw [ht, vertex_sum]
      simp only [h, countTrue, Function.comp_apply]
    have hi : ∃ i, countTrue (c ∘ inside i) % 2 = 1 := by
      by_contra! hn
      have heven : (∑ i, countTrue (c ∘ inside i)) =
          2 * ∑ i, countTrue (c ∘ inside i) / 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        have := hn i
        omega
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hc
      rw [Nat.odd_iff] at ho
      omega
    obtain ⟨i, hi⟩ := hi
    simp only [h, show jump (c hub) (c hub) = 0 by simp [jump], sum_const_zero, zero_add]
    refine le_trans ((cost_bounds (c hub) (c hub) _).2.2 rfl hi) ?_
    exact single_le_sum (fun j _ ↦ by
      simpa [jump] using (cost_bounds (c hub) (c hub) (c ∘ inside j)).1) (mem_univ i)
  · refine h.trans (add_le_add_right ?_ _)
    rw [changes, mul_sum]
    exact sum_le_sum fun i _ ↦ (cost_bounds _ _ _).1

private def inc (v : Vertex) (e : Edge) : ℤ := if v ∈ wheel.ends e then 1 else 0

private lemma degree_sum (v : Vertex) : (∑ e, inc v e) = wheel.degree v := by
  classical
  simp only [inc, sum_boole, EdgeIndexedMultigraph.degree, EdgeIndexedMultigraph.Inc,
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

private lemma degree_cut (v : Vertex) : width (fun u ↦ decide (v = u)) = wheel.degree v := by
  rw [← degree_sum]
  apply sum_congr rfl
  intro e _
  have hn := distinct e
  simp only [inc, wheel, Sym2.mem_iff, jump]
  by_cases h : v = (ends e).1
  · simp [h, hn]
  · simp [h]

private lemma inc_eq (u : Vertex) (e : Edge) : inc u e =
    (if u = (ends e).1 then 1 else 0) + (if u = (ends e).2 then 1 else 0) := by
  simp only [inc, wheel, Sym2.mem_iff]
  by_cases hu : u = (ends e).1 <;> simp [hu, distinct e]

-- The lower bound on singleton cuts is tight everywhere, by double counting.
private lemma regular (v : Vertex) : wheel.degree v = 13 := by
  have h (u : Vertex) : (13 : ℤ) ≤ wheel.degree u := by
    have hw := odd_cut {u} (by simp)
    rw [← degree_cut, width_eq, show {w | decide (u = w)} = (↑({u} : Finset Vertex) : Set Vertex)
      by ext; simp [eq_comm]]
    exact_mod_cast hw
  have ht : ∑ _u : Vertex, (13 : ℤ) = ∑ u, (wheel.degree u : ℤ) := by
    simp_rw [← degree_sum]
    rw [sum_comm (f := inc)]
    have he (e : Edge) : ∑ u, inc u e = 2 := by
      simp [inc_eq, sum_add_distrib]
    simp only [he, sum_const, card_univ, nsmul_eq_mul]
    have hc : Fintype.card Pair = 66 := by decide +kernel
    simp [Vertex, Edge, Link, hc, ZMod.card, Core]
  have hv := (sum_eq_sum_iff_of_le (fun i _ ↦ h i)).mp ht v (mem_univ v)
  omega

/-! ### From a real flow to a cut inequality -/

private def coeff (head : Edge → Vertex) (v : Vertex) (e : Edge) : ℤ :=
  2 * (if head e = v then 1 else 0) - inc v e

private lemma coeff_cut (head : Edge → Vertex) (c : Vertex → Bool) (e : Edge)
    (hh : head e ∈ wheel.ends e) :
    |∑ v, bit (c v) * coeff head v e| = jump (c (ends e).1) (c (ends e).2) := by
  simp only [coeff, inc_eq, mul_sub, mul_add, mul_ite, mul_one, mul_zero,
    sum_sub_distrib, sum_add_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte]
  rcases Sym2.mem_iff.mp hh with h | h <;> rw [h] <;>
    cases c (ends e).1 <;> cases c (ends e).2 <;> decide

private def Balanced (d : Vertex → ℤ) : Prop :=
  (∀ v, d v = 1 ∨ d v = -1) ∧
    ∀ c : Vertex → Bool, 41 * |∑ v, bit (c v) * d v| ≤ 6 * width c

-- For 1 ≤ |φ| ≤ 47/35, the error 41 sign(φ) - 35 φ is at most 6 in absolute value.
-- Its divergence is 41 times the signed degree since the flow has zero divergence.
private lemma balanced_of_flow {r : ℝ} (hr : r ≤ 82 / 35) (hf : HasNowhereZeroFlow wheel r) :
    ∃ d, Balanced d := by
  obtain ⟨head, φ, hh, hφ, hcon⟩ := hf
  let s (e : Edge) : ℤ := if φ e < 0 then -1 else 1
  let w (e : Edge) : ℝ := 41 * (s e : ℝ) - 35 * φ e
  let d (v : Vertex) := ∑ e, coeff head v e * s e
  have hw (e : Edge) : |w e| ≤ 6 := by
    have ⟨hl, hu⟩ := hφ e
    unfold w s
    split
    · rename_i h
      rw [abs_of_neg h] at hl hu
      norm_num
      rw [abs_le]
      constructor <;> linarith
    · rename_i h
      rw [abs_of_nonneg (not_lt.mp h)] at hl hu
      norm_num
      rw [abs_le]
      constructor <;> linarith
  have hz (v : Vertex) : (∑ e, (coeff head v e : ℝ) * φ e) = 0 := by
    rw [← sub_eq_zero.mpr (hcon v), ← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    by_cases he : head e = v
    · have hv : v ∈ wheel.ends e := he ▸ hh e
      simp [coeff, inc, he, hv]
    · by_cases hv : v ∈ wheel.ends e <;> simp [coeff, inc, he, hv]
  have hd (v : Vertex) : (41 : ℝ) * d v = ∑ e, (coeff head v e : ℝ) * w e := by
    unfold d w
    simp only [mul_sub, sum_sub_distrib, Int.cast_sum, Int.cast_mul]
    rw [show (∑ e, (coeff head v e : ℝ) * (35 * φ e)) = 0 by
      simp_rw [mul_left_comm (coeff head v _ : ℝ) 35, ← mul_sum, hz, mul_zero], sub_zero]
    simp_rw [mul_left_comm (coeff head v _ : ℝ) 41, ← mul_sum]
  have bound (c : Vertex → Bool) : 41 * |∑ v, bit (c v) * d v| ≤ 6 * width c := by
    suffices |(41 : ℝ) * ↑(∑ v, bit (c v) * d v)| ≤ 6 * (width c : ℝ) by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 41)] at this
      exact_mod_cast this
    simp only [Int.cast_sum, Int.cast_mul, mul_sum]
    simp_rw [mul_left_comm (41 : ℝ) (bit _ : ℝ), hd, mul_sum]
    rw [sum_comm]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [width, Int.cast_sum, mul_sum]
    apply sum_le_sum
    intro e _
    simp only [← mul_assoc, ← sum_mul, abs_mul]
    have hc := congrArg (Int.cast : ℤ → ℝ) (coeff_cut head c e (hh e))
    rw [Int.cast_abs, Int.cast_sum] at hc
    simp only [Int.cast_mul] at hc
    rw [mul_comm (6 : ℝ), ← hc]
    exact mul_le_mul_of_nonneg_left (hw e) (abs_nonneg _)
  refine ⟨d, ?_, bound⟩
  intro v
  have hb := bound fun u ↦ decide (v = u)
  rw [degree_cut, regular] at hb
  have hb' : 41 * |d v| ≤ 6 * 13 := by simpa [bit, ite_mul] using hb
  have hv := abs_le.mp (show |d v| ≤ 1 by omega)
  have he : d v + 13 = 2 * ∑ e, (coeff head v e * s e + inc v e) / 2 := by
    unfold d
    rw [show (13 : ℤ) = ∑ e, inc v e by rw [degree_sum, regular]; rfl,
      ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro e _
    unfold s coeff
    split_ifs <;> omega
  omega

/-! ### Eliminating the interiors of the links -/

private lemma link_inequality {d : Vertex → ℤ} (hd : Balanced d) (q : Rim → Bool)
    (b : Rim → Core → Bool) :
    41 * |(∑ i, bit (q i) * d (rim i)) + ∑ i, ∑ v, bit (b i v) * d (inside i v)| ≤
      6 * (countTrue q + ∑ i, cost (q i) (q (i + 1)) (b i)) := by
  let c : Vertex → Bool := Sum.elim (fun _ ↦ false) (Sum.elim q (Function.uncurry b))
  have h := hd.2 c
  rw [vertex_sum, width_formula] at h
  have he (i : Rim) : jump (c hub) (c (rim i)) = bit (q i) := by
    change jump false (q i) = _
    cases q i <;> decide
  simp only [he, show bit (c hub) = 0 from rfl, zero_mul, zero_add] at h
  exact h

private lemma signed_sum {α : Type} [Fintype α] (f : α → ℤ) (h : ∀ v, f v = 1 ∨ f v = -1) :
    (∑ v, f v) = 2 * countTrue (fun v ↦ decide (f v = 1)) - Fintype.card α := by
  have he (v : α) : f v = 2 * bit (decide (f v = 1)) - 1 := by
    rcases h v with h | h <;> rw [h] <;> decide
  rw [sum_congr rfl (fun v _ ↦ he v), sum_sub_distrib, ← mul_sum]
  simp [countTrue]

-- All twelve vertices together have only twelve edges to the outside. Their signed sum is
-- even, and the cut inequality puts its absolute value strictly below two.
private lemma half_core {d : Vertex → ℤ} (hd : Balanced d) (i : Rim) :
    (∑ v, d (inside i v)) = 0 ∧ countTrue (fun v ↦ decide (d (inside i v) = 1)) = 6 := by
  have h := link_inequality hd (fun _ ↦ false) (fun j _ ↦ decide (j = i))
  have hc (j : Rim) : cost false false (fun _ ↦ decide (j = i)) = if j = i then 12 else 0 := by
    rw [cost_const]
    by_cases he : j = i <;> simp [jump, he]
  simp [hc, countTrue, bit, ite_mul] at h
  have he := signed_sum (fun v ↦ d (inside i v)) (fun v ↦ hd.1 _)
  rw [Fintype.card_fin] at he
  have := abs_le.mp (show |∑ v, d (inside i v)| ≤ 1 by omega)
  omega

-- For a link split by the cut, include just the six positive vertices. At most 46 edges
-- cross, so after paying for those six vertices the link contributes at most 6·46 - 41·6 = 30.
private lemma rim_bound {d : Vertex → ℤ} (hd : Balanced d) (q : Rim → Bool) :
    41 * (∑ i, bit (q i) * d (rim i)) ≤ 6 * countTrue q + 30 * changes q := by
  let b (i : Rim) (v : Core) :=
    if q i = q (i + 1) then q i else decide (d (inside i v) = 1)
  have hi (i : Rim) : 6 * cost (q i) (q (i + 1)) (b i) ≤
      41 * (∑ v, bit (b i v) * d (inside i v)) + 30 * jump (q i) (q (i + 1)) := by
    obtain ⟨hz, hp⟩ := half_core hd i
    by_cases he : q i = q (i + 1)
    · have hb : b i = fun _ ↦ q i := by funext v; simp [b, he]
      rw [hb, ← he, cost_const, ← mul_sum, hz]
      simp [jump]
    · have hv (v : Core) : bit (b i v) * d (inside i v) = bit (decide (d (inside i v) = 1)) := by
        rcases hd.1 (inside i v) with h | h <;> simp [b, he, h, bit]
      rw [sum_congr rfl (fun v _ ↦ hv v), ← countTrue, hp, show jump (q i) (q (i + 1)) = 1 by
        simp [jump, he]]
      have := (cost_bounds _ _ (b i)).2.1 he
      omega
  have ht := sum_le_sum (s := univ) (fun i _ ↦ hi i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← changes] at ht
  have hb := link_inequality hd q b
  have hl := le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by decide : (0 : ℤ) ≤ 41)) hb
  omega

-- An adjacent positive pair would require 82 units, but its two spokes and two boundary
-- links provide at most 12 + 60. The same applies with the signs reversed.
private lemma not_both_positive {d : Vertex → ℤ} (hd : Balanced d) (i : Rim)
    (hi : d (rim i) = 1) (hj : d (rim (i + 1)) = 1) : False := by
  let q (j : Rim) := decide (j = i ∨ j = i + 1)
  have hn : i ≠ i + 1 := by simp only [ne_eq, left_eq_add]; decide
  have hq (j : Rim) : bit (q j) = (if j = i then 1 else 0) + (if j = i + 1 then 1 else 0) := by
    by_cases h : j = i <;> simp [bit, q, h, hn]
  have hjump (j : Rim) : jump (q j) (q (j + 1)) ≤
      bit (q j) + bit (q (j + 1)) - (if j = i then 2 else 0) := by
    by_cases h : j = i
    · simp [q, h, bit, jump]
    · rw [ite_eq_right h, sub_zero]
      cases q j <;> cases q (j + 1) <;> decide
  have ht := sum_le_sum (s := univ) (fun j _ ↦ hjump j)
  rw [sum_sub_distrib, sum_add_distrib, shift (fun j ↦ bit (q j)), ← changes] at ht
  have hc : countTrue q = 2 := by simp [countTrue, hq, sum_add_distrib]
  rw [← countTrue, hc, sum_ite_eq', ite_eq_left (mem_univ i)] at ht
  have h := rim_bound hd q
  rw [hc] at h
  simp only [hq, add_mul, ite_mul, zero_mul, one_mul, sum_add_distrib, sum_ite_eq', mem_univ,
    ↓reduceIte, hi, hj] at h
  omega

private lemma impossible {d : Vertex → ℤ} (hd : Balanced d) : False := by
  have hn : Balanced (fun v ↦ -d v) := by
    refine ⟨fun v ↦ ?_, fun c ↦ ?_⟩
    · rcases hd.1 v with h | h <;> simp [h]
    · simpa only [mul_neg, sum_neg_distrib, abs_neg] using hd.2 c
  have he (i : Rim) : d (rim i) + d (rim (i + 1)) = 0 := by
    rcases hd.1 (rim i) with h | h <;> rcases hd.1 (rim (i + 1)) with h' | h'
    · exact (not_both_positive hd i h h').elim
    · omega
    · omega
    · exact (not_both_positive hn i (by omega) (by omega)).elim
  have ht := sum_eq_zero (s := univ) (fun i _ ↦ he i)
  rw [sum_add_distrib, shift (fun i ↦ d (rim i))] at ht
  have hs := signed_sum (fun i ↦ d (rim i)) (fun i ↦ hd.1 _)
  rw [ZMod.card] at hs
  omega

/-- **Steffen's circular flow conjecture is false.** It is not true that for each natural
$t > 1$, every finite loopless $(2t+1)$-regular multigraph with at least $2t+1$ edges leaving
each odd vertex set admits a nowhere-zero real flow and has circular flow number at most
$2+2/t$. Here the number is the totalised real infimum of all $r$ admitting an orientation
and real edge values with equal incoming and outgoing sums at each vertex and absolute values
in $[1,r-1]$. With no edges every real $r$ qualifies and this infimum is $0$.

Sources:
- E. Steffen, *Circular flow numbers of r-graphs*, Open Problem Garden, node 59997
  (not read; unverified), http://www.openproblemgarden.org/op/circular_flow_numbers_of_r_graphs.
- Resolution: [D. Mattiolo and E. Steffen, *Edge colorings and circular flows on regular graphs*
  (§1, Conjecture 1.5; Corollary 3.5)][mattiolo2022edge] (not read; unverified).
-/
public theorem circularFlowOddRegularGraphs_refuted : ¬ circularFlowOddRegularGraphs := by
  intro h
  obtain ⟨hne, hle⟩ := h 6 (by decide) Vertex Edge wheel ⟨regular, odd_cut⟩
  have hl : 82 / 35 ≤ sInf {r : ℝ | HasNowhereZeroFlow wheel r} := by
    refine le_csInf hne fun r hr ↦ le_of_not_gt fun hgt ↦ ?_
    obtain ⟨d, hd⟩ := balanced_of_flow hgt.le hr
    exact impossible hd
  norm_num at hle
  linarith

end MathlibExt.GraphTheory.CircularFlowOddRegularGraphsOpenGardenProblem59997Wanted
