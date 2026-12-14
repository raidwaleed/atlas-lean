/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.PlanarConvexHullShared
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sorting reduces to the planar convex hull problem

This module proves `sortingReducesToPlanarConvexHull` (Kirkpatrick–Seidel 1986, §1; Shamos's
observation): lifting $n \ge 3$ distinct real numbers $x_1, \dots, x_n$ to the parabola
$x \mapsto (x, x^2)$ yields a finite planar point set $P$ in which every point is an extreme
vertex ($V = P$). Every counterclockwise vertex cycle of $P$ starting at the least-$x$ vertex
lists the points in strictly increasing $x$-order, so rotating any hull-algorithm output to its
least-$x$ vertex and projecting onto the first coordinate recovers the sorted list with linear
overhead $8n$.

## Proof overview

1. **Parabola orientation formula**: $\mathrm{planarTurn}\,(x, x^2)\,(y, y^2)\,(z, z^2) =
   (y - x)(z - x)(z - y)$.
2. **All points are hull vertices ($V = P$)**: For each $(x, x^2) \in P$, the open half-plane
   $\{(u, v) : v - 2xu + x^2 > 0\}$ is convex, contains $P \setminus \{(x, x^2)\}$, and excludes
   $(x, x^2)$.
3. **Uniqueness of counterclockwise order**: In any `IsHullCycle` starting at the least-$x$
   vertex $a$, a backward step $v.1 < u.1$ forces $v.1 \le q.1 \le u.1$ for all $q \in P$, hence
   $v = a$, contradicting `Nodup`. Thus the list is strictly increasing in $x$ and projects to
   `xs.mergeSort (· ≤ ·)`.
4. **Existence and rotation**: Lifting `xs.mergeSort (· ≤ ·)` produces a valid `IsHullCycle` of
   length $n$, and `rotateToLeastX` preserves `IsHullCycle` while placing the least-$x$ vertex at
   the head.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

/-- Index of the first point attaining the least `x`-coordinate of a hull cycle. -/
noncomputable def leastXIdx (cyc : List (ℝ × ℝ)) : ℕ := by
  classical
  exact
    let x0 : ℝ := ((cyc.map Prod.fst).min?).getD 0
    cyc.findIdx (fun p => decide (p.1 = x0))

/-- Rotate a cyclic hull listing left so it starts at its least-`x` point. -/
noncomputable def rotateToLeastX (cyc : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  cyc.rotate (leastXIdx cyc)

/-- Post-processing of a hull cycle: rotate to the least-`x` vertex, project to `x`. -/
noncomputable def hullOutputToSorted (cyc : List (ℝ × ℝ)) : List ℝ :=
  (rotateToLeastX cyc).map Prod.fst

/-- Sorting by convex hull: lift the input to the parabola, run the hull algorithm,
rotate its cyclic output to the least-`x` vertex and project to `x`-coordinates.

The cost model charges `8 * xs.length` in addition to the time reported by the hull call. This is a
stipulated overhead, not a count of operations performed by the list functions. -/
noncomputable def sortViaHull (hullAlg : List (ℝ × ℝ) → TimeM ℕ (List (ℝ × ℝ)))
    (xs : List ℝ) : TimeM ℕ (List ℝ) :=
  let pts := xs.map fun x => (x, x ^ 2)
  let res := hullAlg pts
  ⟨hullOutputToSorted res.ret, res.time + 8 * xs.length⟩

/-- A valid hull-algorithm output for vertices `V` with hull `K`: a duplicate-free
counterclockwise vertex cycle covering `V`. Each consecutive edge and the closing
edge (reached by folding the head back under the tail) keeps `K` on its left,
matching the `planarConvexHull` boundary specification. -/
def IsHullCycle (V : Finset (ℝ × ℝ)) (K : Set (ℝ × ℝ)) (cyc : List (ℝ × ℝ)) : Prop :=
  cyc.Nodup ∧ cyc.toFinset = V ∧
  ∀ u v, (u, v) ∈ cyc.zip (cyc.tail ++ cyc.head?.toList) →
    ∀ p ∈ K, 0 ≤ planarTurn u v p

private def lift (x : ℝ) : ℝ × ℝ := (x, x ^ 2)

private lemma lift_injective : Function.Injective lift := by
  intro x y h
  exact congrArg Prod.fst h

private lemma planarTurn_eq (a b c : ℝ × ℝ) :
    planarTurn a b c = (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) := by
  simp [planarTurn, Matrix.det_fin_two]

private lemma planarTurn_lift (x y z : ℝ) :
    planarTurn (lift x) (lift y) (lift z) = (y - x) * (z - x) * (z - y) := by
  rw [planarTurn_eq]
  simp only [lift]
  ring

private lemma convex_nonneg_planarTurn (u v : ℝ × ℝ) :
    Convex ℝ {p : ℝ × ℝ | 0 ≤ planarTurn u v p} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, planarTurn_eq] at hp hq ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  have hlin : (v.1 - u.1) * (a * p.2 + b * q.2 - u.2) -
      (v.2 - u.2) * (a * p.1 + b * q.1 - u.1) =
      a * ((v.1 - u.1) * (p.2 - u.2) - (v.2 - u.2) * (p.1 - u.1)) +
      b * ((v.1 - u.1) * (q.2 - u.2) - (v.2 - u.2) * (q.1 - u.1)) := by
    have h1 : u.1 = a * u.1 + b * u.1 := by linear_combination -u.1 * hab
    have h2 : u.2 = a * u.2 + b * u.2 := by linear_combination -u.2 * hab
    calc
      (v.1 - u.1) * (a * p.2 + b * q.2 - u.2) - (v.2 - u.2) * (a * p.1 + b * q.1 - u.1)
          = (v.1 - u.1) * (a * p.2 + b * q.2 - (a * u.2 + b * u.2)) -
            (v.2 - u.2) * (a * p.1 + b * q.1 - (a * u.1 + b * u.1)) := by rw [← h1, ← h2]
      _ = _ := by ring
  rw [hlin]
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)

private lemma planarHullVertices_lift (xs : List ℝ) :
    planarHullVertices (xs.map lift).toFinset = (xs.map lift).toFinset := by
  classical
  set P := (xs.map lift).toFinset
  ext p
  simp only [planarHullVertices, Finset.mem_filter, and_iff_left_iff_imp]
  intro hp
  have hp_list : p ∈ xs.map lift := List.mem_toFinset.mp hp
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp_list
  let H : Set (ℝ × ℝ) := {q | 0 < q.2 - 2 * x * q.1 + x ^ 2}
  have hconv : Convex ℝ H := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [H, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hq₁ hq₂ ⊢
    have hlin : a * q₁.2 + b * q₂.2 - 2 * x * (a * q₁.1 + b * q₂.1) + x ^ 2 =
        a * (q₁.2 - 2 * x * q₁.1 + x ^ 2) + b * (q₂.2 - 2 * x * q₂.1 + x ^ 2) := by
      have hx2 : x ^ 2 = a * x ^ 2 + b * x ^ 2 := by linear_combination -(x ^ 2) * hab
      calc
        a * q₁.2 + b * q₂.2 - 2 * x * (a * q₁.1 + b * q₂.1) + x ^ 2
            = a * q₁.2 + b * q₂.2 - 2 * x * (a * q₁.1 + b * q₂.1) +
              (a * x ^ 2 + b * x ^ 2) := by rw [← hx2]
        _ = _ := by ring
    rw [hlin]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hq₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hq₁) (mul_nonneg hb hq₂.le)
  have hsub : (↑(P.erase (lift x)) : Set (ℝ × ℝ)) ⊆ H := by
    intro q hq
    simp only [Finset.mem_coe, Finset.mem_erase] at hq
    obtain ⟨hne, hqP⟩ := hq
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hqP)
    have hyx : y ≠ x := fun h => hne (congrArg lift h)
    simp only [H, Set.mem_ofPred_eq, lift]
    have hsq : y ^ 2 - 2 * x * y + x ^ 2 = (y - x) ^ 2 := by ring
    rw [hsq]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hyx)
  intro hmem
  have hH : lift x ∈ H := convexHull_min hsub hconv hmem
  simp only [H, Set.mem_ofPred_eq, lift] at hH
  linarith

private lemma mem_cycleEdges_iff {α : Type*} (l : List α) (u v : α) :
    (u, v) ∈ l.zip (l.tail ++ l.head?.toList) ↔
      ∃ (i : ℕ) (hi : i < l.length),
        l[i] = u ∧ l[(i + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = v := by
  cases l with
  | nil => simp
  | cons a t =>
    have hlen : (t ++ [a]).length = (a :: t).length := by simp
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, hpair⟩
      have hi' : i < (a :: t).length := by simpa using hi
      refine ⟨i, hi', ?_, ?_⟩
      · have := congrArg Prod.fst hpair
        simpa using this
      · have h2 := congrArg Prod.snd hpair
        simp only [List.getElem_zip, List.tail_cons, List.head?_cons, Option.toList_some] at h2
        by_cases hit : i < t.length
        · have hmod : (i + 1) % (t.length + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [List.length_cons, hmod, List.getElem_cons_succ]
          simpa [List.getElem_append_left hit] using h2
        · have hi_eq : i = t.length := by simp at hi'; omega
          subst hi_eq
          have hmod : (t.length + 1) % (t.length + 1) = 0 := Nat.mod_self _
          simp only [List.length_cons, hmod, List.getElem_cons_zero]
          simpa [List.getElem_append_right (le_refl t.length)] using h2
    · rintro ⟨i, hi, hu, hv⟩
      have hi' : i < ((a :: t).zip ((a :: t).tail ++ (a :: t).head?.toList)).length := by
        simpa using hi
      refine ⟨i, hi', ?_⟩
      apply Prod.ext
      · simpa using hu
      · simp only [List.getElem_zip, List.tail_cons, List.head?_cons, Option.toList_some]
        by_cases hit : i < t.length
        · have hmod : (i + 1) % (t.length + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [List.length_cons, hmod, List.getElem_cons_succ] at hv
          simpa [List.getElem_append_left hit] using hv
        · have hi_eq : i = t.length := by simp at hi; omega
          subst hi_eq
          have hmod : (t.length + 1) % (t.length + 1) = 0 := Nat.mod_self _
          simp only [List.length_cons, hmod, List.getElem_cons_zero] at hv
          simpa [List.getElem_append_right (le_refl t.length)] using hv

private lemma isHullCycle_rotate {V : Finset (ℝ × ℝ)} {K : Set (ℝ × ℝ)}
    {cyc : List (ℝ × ℝ)} (hcyc : IsHullCycle V K cyc) (k : ℕ) :
    IsHullCycle V K (cyc.rotate k) := by
  obtain ⟨hnodup, hfin, hedges⟩ := hcyc
  refine ⟨List.nodup_rotate.mpr hnodup, ?_, ?_⟩
  · ext p
    simp [← hfin, List.mem_rotate]
  · intro u v huv p hp
    rw [mem_cycleEdges_iff] at huv
    obtain ⟨i, hi, hu, hv⟩ := huv
    have hlen : (cyc.rotate k).length = cyc.length := by simp
    have hpos : 0 < cyc.length := by omega
    let j := (i + k) % cyc.length
    have hj : j < cyc.length := Nat.mod_lt _ hpos
    have h1 : cyc[j] = u := by
      simpa [j, List.getElem_rotate] using hu
    have h2 : cyc[(j + 1) % cyc.length]'(Nat.mod_lt _ hpos) = v := by
      have hidx : ((i + 1) % (cyc.rotate k).length + k) % cyc.length = (j + 1) % cyc.length := by
        rw [hlen]
        dsimp only [j]
        rw [Nat.mod_add_mod, Nat.mod_add_mod]
        congr 1
        omega
      have hv' : cyc[((i + 1) % (cyc.rotate k).length + k) % cyc.length]'(Nat.mod_lt _ hpos) =
          v := by
        simpa [List.getElem_rotate] using hv
      convert hv' using 2
      exact hidx.symm
    exact hedges u v ((mem_cycleEdges_iff cyc u v).mpr ⟨j, hj, h1, h2⟩) p hp

private lemma pairwise_lt_of_chain {l : List (ℝ × ℝ)}
    (hstep : ∀ (i : ℕ) (h : i + 1 < l.length), l[i].1 < l[i + 1].1) :
    l.Pairwise (fun p q => p.1 < q.1) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hmono : ∀ d : ℕ, ∀ (hi' : i + d + 1 < l.length), l[i].1 < l[i + d + 1].1 := by
    intro d
    induction d with
    | zero => intro hi'; exact hstep i hi'
    | succ d ih =>
      intro hi'
      exact lt_trans (ih (by omega)) (hstep (i + d + 1) hi')
  have hdj : i + (j - i - 1) + 1 = j := by omega
  simpa [hdj] using hmono (j - i - 1) (by omega)

private lemma list_eq_of_perm_of_pairwise_lt {l₁ l₂ : List ℝ}
    (hperm : l₁.Perm l₂) (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) :
    l₁ = l₂ :=
  hperm.eq_of_pairwise (fun _ _ _ _ hab hba => le_antisymm hab hba)
    (h₁.imp le_of_lt) (h₂.imp le_of_lt)

private lemma rotateToLeastX_head_eq {V : Finset (ℝ × ℝ)} {K : Set (ℝ × ℝ)}
    {cyc : List (ℝ × ℝ)} (hcyc : IsHullCycle V K cyc) {a : ℝ × ℝ}
    (haV : a ∈ V) (ha_min : ∀ p ∈ V, a.1 ≤ p.1)
    (huniq : ∀ p ∈ V, p.1 = a.1 → p = a) :
    (rotateToLeastX cyc).head? = some a := by
  classical
  have ha_mem : a ∈ cyc := List.mem_toFinset.mp (hcyc.2.1.symm ▸ haV)
  have hne : cyc ≠ [] := List.ne_nil_of_mem ha_mem
  have hmap_ne : cyc.map Prod.fst ≠ [] := by simpa using hne
  cases hmin : (cyc.map Prod.fst).min? with
  | none => exact absurd (List.min?_eq_none_iff.mp hmin) hmap_ne
  | some x0 =>
    have hx0_mem : x0 ∈ cyc.map Prod.fst := List.min?_mem hmin
    have hx0_le : ∀ y ∈ cyc.map Prod.fst, x0 ≤ y := fun y hy =>
      (List.min?_eq_some_iff.mp hmin).2 y hy
    have hx0_eq : x0 = a.1 := by
      apply le_antisymm
      · exact hx0_le a.1 (List.mem_map_of_mem ha_mem)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx0_mem
        exact ha_min p (hcyc.2.1 ▸ List.mem_toFinset.mpr hp)
    have hidx_eq : leastXIdx cyc = cyc.findIdx (fun p => decide (p.1 = a.1)) := by
      simp only [leastXIdx, hmin, Option.getD_some, hx0_eq]
    have hex : ∃ p ∈ cyc, decide (p.1 = a.1) = true := ⟨a, ha_mem, by simp⟩
    have hlt : cyc.findIdx (fun p => decide (p.1 = a.1)) < cyc.length :=
      List.findIdx_lt_length.mpr hex
    have hsat : (cyc[cyc.findIdx (fun p => decide (p.1 = a.1))]'hlt).1 = a.1 := by
      have h := List.findIdx_getElem (p := fun p : ℝ × ℝ => decide (p.1 = a.1)) (w := hlt)
      simpa using h
    have hpt : cyc[cyc.findIdx (fun p => decide (p.1 = a.1))]'hlt = a := by
      apply huniq _ (hcyc.2.1 ▸ List.mem_toFinset.mpr (List.getElem_mem hlt)) hsat
    have hpos : 0 < (rotateToLeastX cyc).length := by
      rw [rotateToLeastX, List.length_rotate]
      exact List.length_pos_of_ne_nil hne
    rw [List.head?_eq_some_iff]
    refine ⟨(rotateToLeastX cyc).tail, ?_⟩
    have hget0 : (rotateToLeastX cyc)[0]'hpos = a := by
      simp only [rotateToLeastX, hidx_eq, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hlt, hpt]
    cases hr : rotateToLeastX cyc with
    | nil => simp [hr] at hpos
    | cons hd tl =>
      simp only [hr, List.getElem_cons_zero] at hget0
      simp [hget0]

open Classical in
/-- **Sorting reduces to the planar convex hull problem.** Let `xs` list `n ≥ 3`
distinct real numbers and let `pts` lift each `x` to `(x, x ^ 2)` on the parabola.
Every lifted point is a vertex of the convex hull `K` of the lifted set. Every
counterclockwise vertex cycle starting at the least-`x` vertex lists the points in
strictly increasing `x`, hence projects to the sorted input; such a listing exists.
If the hull call returns a valid cycle and reports cost at most `T(n)`, then `sortViaHull` returns
the sorted input with reported cost at most `T(n) + 8 * n`. The sources describe the linear-overhead
reduction; the constant `8` is the charge chosen here.

Sources: D. G. Kirkpatrick and R. Seidel, "The ultimate planar convex hull
algorithm?", SIAM Journal on Computing 15(1) (1986), 287–299, §1 (Shamos's
observation), https://doi.org/10.1137/0215021; D. M. Mount, CMSC 754:
Computational Geometry, Spring 2020, Lecture 3,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf. -/
theorem sortingReducesToPlanarConvexHull (xs : List ℝ) (n : ℕ)
    (hcard : xs.toFinset.card = n) (hn : 3 ≤ n)
    (hnodup : xs.Nodup) :
    let pts := xs.map fun x => (x, x ^ 2)
    let P := pts.toFinset
    let V := planarHullVertices P
    let K := convexHull ℝ (↑P : Set (ℝ × ℝ))
    let sorted := xs.mergeSort (· ≤ ·)
    V = P ∧
    (∀ (out : List (ℝ × ℝ)) (a : ℝ × ℝ),
      a ∈ V → (∀ p ∈ V, a.1 ≤ p.1) →
      out.head? = some a → IsHullCycle V K out →
      out.Pairwise (fun p q => p.1 < q.1) ∧ out.map Prod.fst = sorted) ∧
    (∃ (out : List (ℝ × ℝ)) (a : ℝ × ℝ),
      a ∈ V ∧ (∀ p ∈ V, a.1 ≤ p.1) ∧
      out.head? = some a ∧ IsHullCycle V K out ∧ out.length = n) ∧
    ∀ (hullAlg : List (ℝ × ℝ) → TimeM ℕ (List (ℝ × ℝ))) (T : ℕ → ℕ),
      IsHullCycle V K (hullAlg pts).ret → (hullAlg pts).time ≤ T n →
      let s := sortViaHull hullAlg xs
      s.ret = sorted ∧ s.time ≤ T n + 8 * n := by
  intro pts P V K sorted
  have hVP : V = P := planarHullVertices_lift xs
  have hxs_len : xs.length = n := by
    rw [← List.toFinset_card_of_nodup hnodup, hcard]
  have hperm_sorted : sorted.Perm xs := List.mergeSort_perm xs (· ≤ ·)
  have hsorted_nodup : sorted.Nodup := hperm_sorted.nodup_iff.mpr hnodup
  have hsorted_len : sorted.length = n := by rw [hperm_sorted.length_eq, hxs_len]
  have hsorted_le : sorted.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) xs
  have hsorted_lt : sorted.Pairwise (· < ·) :=
    (hsorted_le.and hsorted_nodup).imp fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
  have hP_lift : ∀ p ∈ P, p = lift p.1 := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    rfl
  have hP_uniq : ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q := by
    intro p hp q hq heq
    rw [hP_lift p hp, hP_lift q hq, heq]
  -- Clause 2: any hull cycle starting at the least-x vertex is strictly increasing and
  -- projects to `sorted`.
  have hclause2 : ∀ (out : List (ℝ × ℝ)) (a : ℝ × ℝ),
      a ∈ V → (∀ p ∈ V, a.1 ≤ p.1) →
      out.head? = some a → IsHullCycle V K out →
      out.Pairwise (fun p q => p.1 < q.1) ∧ out.map Prod.fst = sorted := by
    intro out a haV hamin hhead hcyc
    obtain ⟨hout_nd, hout_fin, hedges⟩ := hcyc
    have hstep : ∀ (i : ℕ) (hi : i + 1 < out.length), out[i].1 < out[i + 1].1 := by
      intro i hi
      set u := out[i]'(by omega)
      set v := out[i + 1]'hi
      have huP : u ∈ P := hVP ▸ hout_fin ▸ List.mem_toFinset.mpr (List.getElem_mem (by omega))
      have hvP : v ∈ P := hVP ▸ hout_fin ▸ List.mem_toFinset.mpr (List.getElem_mem hi)
      have huv_ne : u ≠ v := fun h => by
        have hidx := (List.Nodup.getElem_inj_iff hout_nd).mp h
        omega
      have huv_xne : u.1 ≠ v.1 := fun h => huv_ne (hP_uniq u huP v hvP h)
      rcases lt_or_gt_of_ne huv_xne with hlt | hgt
      · exact hlt
      · exfalso
        have hedge : (u, v) ∈ out.zip (out.tail ++ out.head?.toList) := by
          rw [mem_cycleEdges_iff]
          refine ⟨i, by omega, rfl, ?_⟩
          have hmod : (i + 1) % out.length = i + 1 := Nat.mod_eq_of_lt hi
          simp [hmod, v]
        have haP : a ∈ P := hVP ▸ haV
        have hturn : 0 ≤ planarTurn u v a :=
          hedges u v hedge a (subset_convexHull ℝ (↑P : Set (ℝ × ℝ)) haP)
        rw [hP_lift u huP, hP_lift v hvP, hP_lift a haP, planarTurn_lift] at hturn
        have hva : v.1 ≤ a.1 := by
          by_contra hlt
          push Not at hlt
          have h1 : 0 < (v.1 - u.1) * (a.1 - u.1) :=
            mul_pos_of_neg_of_neg (by linarith) (by linarith)
          have h2 : (v.1 - u.1) * (a.1 - u.1) * (a.1 - v.1) < 0 :=
            mul_neg_of_pos_of_neg h1 (by linarith)
          linarith
        have hv_eq_a : v = a := hP_uniq v hvP a haP (le_antisymm hva (hamin v (hVP ▸ hvP)))
        have h0_lt : 0 < out.length := by omega
        have hout0 : out[0]'h0_lt = a := by
          cases out with
          | nil => simp at h0_lt
          | cons hd tl =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            simpa using hhead
        have h0eq : out[i + 1]'hi = out[0]'h0_lt := hv_eq_a.trans hout0.symm
        have := (List.Nodup.getElem_inj_iff hout_nd).mp h0eq
        omega
    have hpw : out.Pairwise (fun p q => p.1 < q.1) := pairwise_lt_of_chain hstep
    refine ⟨hpw, ?_⟩
    have hmap_lt : (out.map Prod.fst).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact hpw
    have hmap_nd : (out.map Prod.fst).Nodup := hmap_lt.imp ne_of_lt
    have hmap_perm : (out.map Prod.fst).Perm sorted := by
      refine (List.perm_ext_iff_of_nodup hmap_nd hsorted_nodup).mpr fun x => ?_
      rw [hperm_sorted.mem_iff]
      constructor
      · intro hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        have hpP : p ∈ P := hVP ▸ hout_fin ▸ List.mem_toFinset.mpr hp
        obtain ⟨y, hy, hy_eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hpP)
        have : p.1 = y := by rw [← hy_eq]
        rwa [this]
      · intro hx
        have hlP : lift x ∈ P := List.mem_toFinset.mpr (List.mem_map_of_mem hx)
        have hlout : lift x ∈ out := List.mem_toFinset.mp (hout_fin.symm ▸ hVP.symm ▸ hlP)
        exact List.mem_map.mpr ⟨lift x, hlout, rfl⟩
    exact list_eq_of_perm_of_pairwise_lt hmap_perm hmap_lt hsorted_lt
  -- Clause 3: existence via `sorted.map lift`
  have hsorted_ne : sorted ≠ [] := by
    intro h
    have : sorted.length = 0 := by rw [h]; rfl
    omega
  set out0 := sorted.map lift
  have h0_lt : 0 < sorted.length := List.length_pos_of_ne_nil hsorted_ne
  set a0 := lift (sorted[0]'h0_lt)
  have ha0_mem_P : a0 ∈ P := by
    have h0xs : sorted[0]'h0_lt ∈ xs := hperm_sorted.subset (List.getElem_mem h0_lt)
    exact List.mem_toFinset.mpr (List.mem_map_of_mem h0xs)
  have ha0_min : ∀ p ∈ V, a0.1 ≤ p.1 := by
    intro p hpV
    have hpP : p ∈ P := hVP ▸ hpV
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hpP)
    have hx_sorted : x ∈ sorted := hperm_sorted.symm.subset hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx_sorted
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj0
    · exact le_refl _
    · exact le_of_lt ((List.pairwise_iff_getElem.mp hsorted_lt) 0 j h0_lt hj hj0)
  have hout0_head : out0.head? = some a0 := by
    cases hsr : sorted with
    | nil => exact absurd hsr hsorted_ne
    | cons hd tl =>
      simp only [out0, a0, hsr, List.map_cons, List.head?_cons, List.getElem_cons_zero]
  have hout0_cyc : IsHullCycle V K out0 := by
    refine ⟨hsorted_nodup.map lift_injective, ?_, ?_⟩
    · rw [hVP]
      ext p
      simp only [out0, P, pts, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hperm_sorted.subset hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hperm_sorted.symm.subset hx, rfl⟩
    · intro u v huv
      have hsub : (↑P : Set (ℝ × ℝ)) ⊆ {q : ℝ × ℝ | 0 ≤ planarTurn u v q} := by
        intro q hq
        obtain ⟨z, hz_xs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
        have hz_s : z ∈ sorted := hperm_sorted.symm.subset hz_xs
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz_s
        rw [mem_cycleEdges_iff] at huv
        obtain ⟨i, hi, hu, hv⟩ := huv
        have hi' : i < sorted.length := by simpa [out0] using hi
        have hu' : lift (sorted[i]'hi') = u := by simpa [out0] using hu
        have hv' : lift (sorted[(i + 1) % sorted.length]'(Nat.mod_lt _ h0_lt)) = v := by
          simpa [out0] using hv
        rw [← hu', ← hv', Set.mem_ofPred_eq]
        change 0 ≤ planarTurn (lift (sorted[i]'hi'))
          (lift (sorted[(i + 1) % sorted.length]'(Nat.mod_lt _ h0_lt))) (lift (sorted[k]'hk))
        rw [planarTurn_lift]
        by_cases hilast : i + 1 < sorted.length
        · have hmod : (i + 1) % sorted.length = i + 1 := Nat.mod_eq_of_lt hilast
          simp only [hmod]
          have hxy : sorted[i]'hi' < sorted[i + 1]'hilast :=
            (List.pairwise_iff_getElem.mp hsorted_lt) i (i + 1) hi' hilast (by omega)
          rcases le_or_gt k i with hki | hki
          · have hzx : sorted[k]'hk ≤ sorted[i]'hi' := by
              rcases eq_or_lt_of_le hki with rfl | hlt
              · exact le_refl _
              · exact le_of_lt ((List.pairwise_iff_getElem.mp hsorted_lt) k i hk hi' hlt)
            exact mul_nonneg_of_nonpos_of_nonpos
              (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by linarith)
          · have hyz : sorted[i + 1]'hilast ≤ sorted[k]'hk := by
              rcases eq_or_lt_of_le (show i + 1 ≤ k by omega) with rfl | hlt
              · exact le_refl _
              · exact le_of_lt ((List.pairwise_iff_getElem.mp hsorted_lt) (i + 1) k hilast hk hlt)
            exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        · have hi_eq : i = sorted.length - 1 := by omega
          have hmod : (i + 1) % sorted.length = 0 := by
            have : i + 1 = sorted.length := by omega
            rw [this, Nat.mod_self]
          simp only [hmod]
          have h0i : sorted[0]'h0_lt < sorted[i]'hi' :=
            (List.pairwise_iff_getElem.mp hsorted_lt) 0 i h0_lt hi' (by omega)
          have h0k : sorted[0]'h0_lt ≤ sorted[k]'hk := by
            rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hlt
            · exact le_refl _
            · exact le_of_lt ((List.pairwise_iff_getElem.mp hsorted_lt) 0 k h0_lt hk hlt)
          have hki : sorted[k]'hk ≤ sorted[i]'hi' := by
            rcases eq_or_lt_of_le (show k ≤ i by omega) with rfl | hlt
            · exact le_refl _
            · exact le_of_lt ((List.pairwise_iff_getElem.mp hsorted_lt) k i hk hi' hlt)
          exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
            (by linarith)
      exact fun p hp => convexHull_min hsub (convex_nonneg_planarTurn u v) hp
  have hclause3 : ∃ (out : List (ℝ × ℝ)) (a : ℝ × ℝ),
      a ∈ V ∧ (∀ p ∈ V, a.1 ≤ p.1) ∧
      out.head? = some a ∧ IsHullCycle V K out ∧ out.length = n :=
    ⟨out0, a0, hVP.symm ▸ ha0_mem_P, ha0_min, hout0_head, hout0_cyc,
      by simp [out0, hsorted_len]⟩
  -- Clause 4: `sortViaHull` correctness & time bound
  refine ⟨hVP, hclause2, hclause3, ?_⟩
  intro hullAlg T hret htime
  have hrot_cyc : IsHullCycle V K (rotateToLeastX (hullAlg pts).ret) :=
    isHullCycle_rotate hret _
  have hrot_head : (rotateToLeastX (hullAlg pts).ret).head? = some a0 :=
    rotateToLeastX_head_eq hret (hVP.symm ▸ ha0_mem_P) ha0_min
      (fun p hpV hp1 => hP_uniq p (hVP ▸ hpV) a0 ha0_mem_P hp1)
  have hsorted_eq :=
    (hclause2 (rotateToLeastX (hullAlg pts).ret) a0 (hVP.symm ▸ ha0_mem_P)
      ha0_min hrot_head hrot_cyc).2
  refine ⟨hsorted_eq, ?_⟩
  simp only [sortViaHull, hxs_len]
  dsimp only [pts] at htime
  omega

end Cslib.Algorithms.Lean.Geometry
