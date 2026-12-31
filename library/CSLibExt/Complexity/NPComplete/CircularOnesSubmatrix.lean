/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CircularOnesSubmatrixMemNP
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.UnaryGraph
import CSLibExt.Computability.Complexity.Karp.UnaryGraphFrames
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap

/-!
# SAT reduces to CIRCULAR ONES SUBMATRIX

We derive the reduction here, composing it with the repository's reduction from SAT to
3-coloring. Pad a graph on `n` vertices with an isolated vertex, so that it has `N = n + 1`
vertices. The node of a vertex `v` and a color `c < 3` is `3 v + c`, and node `a` owns the seven
columns `7 a + i` for `i < 7`, so there are `21 N` columns. Two nodes conflict when they have the
same vertex and different colors, or the two endpoints of an edge and the same color. For every
pair of conflicting nodes and every choice of a column of each, there is a row whose `1`'s are
exactly these two columns. The number of columns to select is `K = 7 N`.

A proper coloring selects the seven columns of the node of each vertex and its color. Then no row
has two selected `1`'s, so in every row the `1`'s are consecutive.

Conversely, take any order of `K` selected columns. If a row has exactly two selected `1`'s,
they are cyclically adjacent in that order, so a selected column shares a row with at most two
other selected columns. Hence, if a node has at least three selected columns, no node in conflict
with it has a selected column. A vertex then has at most seven selected columns, and at most six
when none of its nodes has three. As there are `7 N` selected columns, every vertex has a color
whose node has at least three selected columns, and these colors form a proper coloring.

The source credits for the underlying hardness result are those of the original statement,
not sources for this proof: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide
to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR14], comment; K. S. Booth,
*PQ-Tree Algorithms*, Ph.D. thesis, University of California, Berkeley (1975).
-/

namespace MetaMathlibExt.Complexity.NPComplete.CircularOnesSubmatrix

open Cslib.Complexity.Karp
open BitstringEncoding ComplexityTheory Computability

/-! ### The matrix -/

/-- The row of width `w` whose `1`'s are in the columns `p` and `q`. -/
private def pairRow (w p q : ℕ) : List Bool := (List.range w).map fun t => decide (t = p ∨ t = q)

/-- The rows pairing each of the seven columns of node `a` with each of those of node `b`. -/
private def nodeRows (w a b : ℕ) : List (List Bool) :=
  (List.range 7).flatMap fun i => (List.range 7).map fun j => pairRow w (7 * a + i) (7 * b + j)

/-- The rows for the three pairs of distinct colors of vertex `v`. -/
private def vertexRows (w v : ℕ) : List (List Bool) :=
  nodeRows w (3 * v) (3 * v + 1) ++
    (nodeRows w (3 * v + 1) (3 * v + 2) ++ nodeRows w (3 * v) (3 * v + 2))

/-- The rows for the endpoints of the edge `e` with equal colors. -/
private def edgeRows (w : ℕ) (e : ℕ × ℕ) : List (List Bool) :=
  (List.range 3).flatMap fun c => nodeRows w (3 * e.1 + c) (3 * e.2 + c)

private def allRows (n : ℕ) (es : List (ℕ × ℕ)) : List (List Bool) :=
  (List.range (n + 1)).flatMap (vertexRows (21 * (n + 1))) ++
    es.flatMap (edgeRows (21 * (n + 1)))

private def coloringMatrix (n : ℕ) (es : List (ℕ × ℕ)) : ℕ × List (List Bool) × ℕ :=
  (21 * (n + 1), allRows n es, 7 * (n + 1))

private theorem getD_pairRow {w p q t : ℕ} (ht : t < w) :
    (pairRow w p q).getD t false = decide (t = p ∨ t = q) := by
  rw [pairRow, List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map,
    List.getElem_range]

private theorem pairRow_comm (w p q : ℕ) : pairRow w p q = pairRow w q p := by
  simp only [pairRow, or_comm]

private theorem mem_nodeRows {w a b i j : ℕ} (hi : i < 7) (hj : j < 7) :
    pairRow w (7 * a + i) (7 * b + j) ∈ nodeRows w a b := by
  simp only [nodeRows, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨i, hi, j, hj, rfl⟩

private theorem mem_vertexRows {w u c d i j : ℕ} (hd : d < 3) (hcd : c < d) (hi : i < 7)
    (hj : j < 7) : pairRow w (7 * (3 * u + c) + i) (7 * (3 * u + d) + j) ∈ vertexRows w u := by
  simp only [vertexRows, List.mem_append]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      c = 0 ∧ d = 1 ∨ c = 1 ∧ d = 2 ∨ c = 0 ∧ d = 2 := by omega
  · rw [Nat.add_zero]
    exact Or.inl (mem_nodeRows hi hj)
  · exact Or.inr (Or.inl (mem_nodeRows hi hj))
  · rw [Nat.add_zero]
    exact Or.inr (Or.inr (mem_nodeRows hi hj))

private theorem length_of_mem_allRows {n : ℕ} {es : List (ℕ × ℕ)} {r : List Bool}
    (h : r ∈ allRows n es) : r.length = 21 * (n + 1) := by
  have hp {a b : ℕ} (h : r ∈ nodeRows (21 * (n + 1)) a b) : r.length = 21 * (n + 1) := by
    simp only [nodeRows, List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨i, -, j, -, rfl⟩ := h
    simp [pairRow]
  simp only [allRows, vertexRows, edgeRows, List.mem_append, List.mem_flatMap,
    List.mem_range] at h
  rcases h with ⟨u, -, h | h | h⟩ | ⟨e, -, c, -, h⟩ <;> exact hp h

/-! ### Two selected `1`'s of a row are cyclically adjacent -/

/-- If the only selected `1`'s of a row are in the selected columns at positions `j` and `l`,
then `j` and `l` are adjacent in the cyclic order of the positions. -/
private theorem adjacent {K w : ℕ} {f : Fin K → Fin w} (hf : Function.Injective f)
    {j l : Fin K} (hjl : j ≠ l)
    (h : EntriesConsecutive (pairRow w (f j) (f l)) f true ∨
      EntriesConsecutive (pairRow w (f j) (f l)) f false) :
    j.val + 1 = l.val ∨ l.val + 1 = j.val ∨ (j.val = 0 ∧ l.val + 1 = K) ∨
      (l.val = 0 ∧ j.val + 1 = K) := by
  have one (m : Fin K) : (pairRow w (f j) (f l)).getD (f m) false =
      decide (m.val = j.val ∨ m.val = l.val) := by
    simp only [getD_pairRow (f m).isLt, Fin.val_inj, hf.eq_iff]
  have hne : j.val ≠ l.val := fun e => hjl (Fin.ext e)
  have hj := j.isLt
  have hl := l.isLt
  by_contra hc
  unfold EntriesConsecutive at h
  rcases h with h | h
  · -- The position after the earlier `1` lies strictly between the two `1`'s.
    have mid (a b : Fin K) (hab : a.val + 1 < b.val) (ha : a.val = j.val ∨ a.val = l.val)
        (hb : b.val = j.val ∨ b.val = l.val) : False := by
      obtain ⟨c, hc'⟩ : ∃ c : Fin K, c.val = a.val + 1 := ⟨⟨a.val + 1, by omega⟩, rfl⟩
      have := h a c b (Fin.le_def.mpr (by omega)) (Fin.le_def.mpr (by omega))
        (by rw [one, decide_eq_true_eq]; exact ha) (by rw [one, decide_eq_true_eq]; exact hb)
      rw [one, decide_eq_true_eq] at this
      omega
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact mid j l (by omega) (Or.inl rfl) (Or.inr rfl)
    · exact mid l j (by omega) (Or.inr rfl) (Or.inl rfl)
  · -- A `1` with `0`'s on both sides breaks the run of `0`'s, so both `1`'s are at the ends.
    have edge (a : Fin K) (ha : a.val = j.val ∨ a.val = l.val)
        (hs : ∀ b : Fin K, b.val + 1 = a.val ∨ a.val + 1 = b.val →
          b.val ≠ j.val ∧ b.val ≠ l.val) : a.val = 0 ∨ a.val + 1 = K := by
      by_contra hc'
      obtain ⟨b, hb⟩ : ∃ b : Fin K, b.val = a.val - 1 := ⟨⟨a.val - 1, by omega⟩, rfl⟩
      obtain ⟨c, hc''⟩ : ∃ c : Fin K, c.val = a.val + 1 := ⟨⟨a.val + 1, by omega⟩, rfl⟩
      have hb' := hs b (Or.inl (by omega))
      have hc''' := hs c (Or.inr (by omega))
      have := h b a c (Fin.le_def.mpr (by omega)) (Fin.le_def.mpr (by omega))
        (by rw [one, decide_eq_false_iff_not]; omega)
        (by rw [one, decide_eq_false_iff_not]; omega)
      rw [one, decide_eq_false_iff_not] at this
      exact this ha
    have h1 := edge j (Or.inl rfl) fun b hb => ⟨by omega, by omega⟩
    have h2 := edge l (Or.inr rfl) fun b hb => ⟨by omega, by omega⟩
    omega

/-! ### From a selection to a coloring -/

/-- The number of elements `t` of `S` with `t / d = a`. -/
private def blockCount (S : Finset ℕ) (d a : ℕ) : ℕ := (S.filter fun t => t / d = a).card

/-- If node `b` has at least three selected columns and every column of node `a` shares a row
with every column of node `b`, then node `a` has no selected column. -/
private theorem block {n : ℕ} {es : List (ℕ × ℕ)} {f : Fin (7 * (n + 1)) → Fin (21 * (n + 1))}
    (hf : Function.Injective f)
    (hr : ∀ r ∈ allRows n es, EntriesConsecutive r f true ∨ EntriesConsecutive r f false)
    {S : Finset ℕ} (hS : ∀ t, t ∈ S ↔ ∃ j, (f j).val = t) {a b : ℕ} (hab : a ≠ b)
    (hrow : ∀ i j, i < 7 → j < 7 → pairRow (21 * (n + 1)) (7 * a + i) (7 * b + j) ∈ allRows n es)
    (h3 : 3 ≤ blockCount S 7 b) : blockCount S 7 a = 0 := by
  by_contra hne
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨htS, hta⟩ := Finset.mem_filter.mp ht
  obtain ⟨j, rfl⟩ := (hS t).mp htS
  have adj (y : ℕ) (hy : y ∈ S.filter fun t => t / 7 = b) :
      ∃ l : Fin (7 * (n + 1)), (f l).val = y ∧ (j.val + 1 = l.val ∨ l.val + 1 = j.val ∨
        (j.val = 0 ∧ l.val + 1 = 7 * (n + 1)) ∨ (l.val = 0 ∧ j.val + 1 = 7 * (n + 1))) := by
    obtain ⟨hyS, hyb⟩ := Finset.mem_filter.mp hy
    obtain ⟨l, rfl⟩ := (hS y).mp hyS
    refine ⟨l, rfl, adjacent hf (fun e => hab ?_) (hr _ ?_)⟩
    · rw [← hta, ← hyb, e]
    · have := hrow ((f j).val % 7) ((f l).val % 7) (Nat.mod_lt _ (by norm_num))
        (Nat.mod_lt _ (by norm_num))
      rwa [← hta, ← hyb, Nat.div_add_mod, Nat.div_add_mod] at this
  have h3' : 2 < (S.filter fun t => t / 7 = b).card := h3
  obtain ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, h₁₂, h₁₃, h₂₃⟩ := Finset.two_lt_card_iff.mp h3'
  obtain ⟨l₁, rfl, a₁⟩ := adj y₁ hy₁
  obtain ⟨l₂, rfl, a₂⟩ := adj y₂ hy₂
  obtain ⟨l₃, rfl, a₃⟩ := adj y₃ hy₃
  have d₁₂ : l₁.val ≠ l₂.val := fun e => h₁₂ (by rw [Fin.ext e])
  have d₁₃ : l₁.val ≠ l₃.val := fun e => h₁₃ (by rw [Fin.ext e])
  have d₂₃ : l₂.val ≠ l₃.val := fun e => h₂₃ (by rw [Fin.ext e])
  have := l₁.isLt
  have := l₂.isLt
  have := l₃.isLt
  have := j.isLt
  omega

private theorem sound {n : ℕ} {es : List (ℕ × ℕ)} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    {f : Fin (7 * (n + 1)) → Fin (21 * (n + 1))} (hf : Function.Injective f)
    (hr : ∀ r ∈ allRows n es, EntriesConsecutive r f true ∨ EntriesConsecutive r f false) :
    ∃ g, ColProper g es := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = Finset.univ.image fun j => (f j).val := ⟨_, rfl⟩
  have hmem (t : ℕ) : t ∈ S ↔ ∃ j, (f j).val = t := by simp [hS]
  have hcard : S.card = 7 * (n + 1) := by
    rw [hS, Finset.card_image_of_injective (f := fun j => (f j).val) _
      fun a b h => hf (Fin.ext h)]
    simp
  have vrow (u c d i j : ℕ) (hu : u < n + 1) (hc : c < 3) (hd : d < 3) (hcd : c ≠ d)
      (hi : i < 7) (hj : j < 7) :
      pairRow (21 * (n + 1)) (7 * (3 * u + c) + i) (7 * (3 * u + d) + j) ∈ allRows n es := by
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu, ?_⟩)
    rcases Nat.lt_or_gt_of_ne hcd with h | h
    · exact mem_vertexRows hd h hi hj
    · rw [pairRow_comm]
      exact mem_vertexRows hc h hj hi
  have erow (e : ℕ × ℕ) (he : e ∈ es) (c i j : ℕ) (hc : c < 3) (hi : i < 7) (hj : j < 7) :
      pairRow (21 * (n + 1)) (7 * (3 * e.1 + c) + i) (7 * (3 * e.2 + c) + j) ∈ allRows n es :=
    List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨e, he, List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, mem_nodeRows hi hj⟩⟩)
  have h7 (a : ℕ) : blockCount S 7 a ≤ 7 := by
    calc blockCount S 7 a ≤ (Finset.Ico (7 * a) (7 * a + 7)).card :=
          Finset.card_le_card fun t ht => by
            have := (Finset.mem_filter.mp ht).2
            rw [Finset.mem_Ico]
            omega
      _ = 7 := by simp
  have hV (u : ℕ) : blockCount S 21 u ≤ ∑ c ∈ Finset.range 3, blockCount S 7 (3 * u + c) := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro t ht
    obtain ⟨htS, htu⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_biUnion.mpr ⟨t / 7 - 3 * u, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨htS, by omega⟩⟩
  have hsmall (u : ℕ) (hc : ∀ c < 3, blockCount S 7 (3 * u + c) < 3) :
      ∑ c ∈ Finset.range 3, blockCount S 7 (3 * u + c) ≤ 6 :=
    calc ∑ c ∈ Finset.range 3, blockCount S 7 (3 * u + c) ≤ ∑ _c ∈ Finset.range 3, 2 :=
          Finset.sum_le_sum fun c hc' => by
            have := hc c (Finset.mem_range.mp hc')
            omega
      _ = 6 := by simp
  have hle (u : ℕ) (hu : u < n + 1) : blockCount S 21 u ≤ 7 := by
    refine (hV u).trans ?_
    by_cases hc : ∃ c < 3, 3 ≤ blockCount S 7 (3 * u + c)
    · obtain ⟨c, hc3, hcnt⟩ := hc
      rw [Finset.sum_eq_single c (fun d hd hdc => block hf hr hmem (by omega)
        (fun i j hi hj => vrow u d c i j hu (Finset.mem_range.mp hd) hc3 hdc hi hj) hcnt)
        (fun h => absurd (Finset.mem_range.mpr hc3) h)]
      exact h7 _
    · push Not at hc
      have := hsmall u hc
      omega
  have hsum : S.card = ∑ u ∈ Finset.range (n + 1), blockCount S 21 u :=
    Finset.card_eq_sum_card_fiberwise fun t ht => by
      obtain ⟨j, rfl⟩ := (hmem t).mp ht
      have := (f j).isLt
      exact Finset.mem_range.mpr (by omega)
  have hgood (v : ℕ) (hv : v < n + 1) : ∃ c < 3, 3 ≤ blockCount S 7 (3 * v + c) := by
    by_contra hc
    push Not at hc
    have hlt : blockCount S 21 v < 7 := by
      have := hsmall v hc
      have := hV v
      omega
    have := Finset.sum_lt_sum (fun u hu => hle u (Finset.mem_range.mp hu))
      ⟨v, Finset.mem_range.mpr hv, hlt⟩
    rw [← hsum, hcard, Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    omega
  choose! g hg3 hgc using hgood
  refine ⟨fun v => ⟨g v % 3, Nat.mod_lt _ (by norm_num)⟩, fun e he heq => ?_⟩
  obtain ⟨h₁, h₂, h₁₂⟩ := hb e he
  have hg₁ := hg3 e.1 (by omega)
  have hg₂ := hg3 e.2 (by omega)
  have hmod : g e.1 % 3 = g e.2 % 3 := congrArg Fin.val heq
  have hc : g e.1 = g e.2 := by omega
  have h0 := block (a := 3 * e.1 + g e.1) (b := 3 * e.2 + g e.1) hf hr hmem (by omega)
    (fun i j hi hj => erow e he (g e.1) i j hg₁ hi hj) (by rw [hc]; exact hgc e.2 (by omega))
  have := hgc e.1 (by omega)
  omega

/-! ### From a coloring to a selection -/

private theorem complete {n : ℕ} {es : List (ℕ × ℕ)} {g : ℕ → Fin 3} (hg : ColProper g es) :
    ∃ f : Fin (7 * (n + 1)) → Fin (21 * (n + 1)), Function.Injective f ∧
      ∀ r ∈ allRows n es, EntriesConsecutive r f true := by
  -- Position `j` holds column `j % 7` of the node of vertex `j / 7` and its color.
  let f : Fin (7 * (n + 1)) → Fin (21 * (n + 1)) := fun j =>
    ⟨7 * (3 * (j.val / 7) + (g (j.val / 7)).val) + j.val % 7, by
      have := j.isLt
      have := (g (j.val / 7)).isLt
      omega⟩
  have hdiv (j : Fin (7 * (n + 1))) :
      (f j).val / 7 = 3 * (j.val / 7) + (g (j.val / 7)).val := by
    have := (g (j.val / 7)).isLt
    change (7 * (3 * (j.val / 7) + (g (j.val / 7)).val) + j.val % 7) / 7 = _
    omega
  have hnode (j : Fin (7 * (n + 1))) (u c : ℕ) (hc : c < 3) (h : (f j).val / 7 = 3 * u + c) :
      (g u).val = c := by
    have h₁ := hdiv j
    have := (g (j.val / 7)).isLt
    have := (g u).isLt
    have hu : j.val / 7 = u := by omega
    rw [hu] at h₁
    omega
  have hinj : Function.Injective f := by
    intro a b hab
    have h := congrArg Fin.val hab
    have := (g (a.val / 7)).isLt
    have := (g (b.val / 7)).isLt
    change 7 * (3 * (a.val / 7) + (g (a.val / 7)).val) + a.val % 7 =
      7 * (3 * (b.val / 7) + (g (b.val / 7)).val) + b.val % 7 at h
    exact Fin.ext (by omega)
  -- Every row has two `1`'s which are not both selected.
  have hpair (a b : ℕ)
      (hab : ∀ j l : Fin (7 * (n + 1)), (f j).val / 7 = a → (f l).val / 7 = b → False)
      (r : List Bool) (hr : r ∈ nodeRows (21 * (n + 1)) a b) :
      ∃ p q, r = pairRow (21 * (n + 1)) p q ∧
        ∀ j l : Fin (7 * (n + 1)), (f j).val = p → (f l).val = q → False := by
    simp only [nodeRows, List.mem_flatMap, List.mem_map, List.mem_range] at hr
    obtain ⟨i, hi, k, hk, rfl⟩ := hr
    exact ⟨_, _, rfl, fun j l h₁ h₂ => hab j l (by omega) (by omega)⟩
  have hrows (r : List Bool) (hr : r ∈ allRows n es) :
      ∃ p q, r = pairRow (21 * (n + 1)) p q ∧
        ∀ j l : Fin (7 * (n + 1)), (f j).val = p → (f l).val = q → False := by
    simp only [allRows, vertexRows, edgeRows, List.mem_append, List.mem_flatMap,
      List.mem_range] at hr
    rcases hr with ⟨u, -, hr | hr | hr⟩ | ⟨e, he, c, hc, hr⟩
    · refine hpair _ _ (fun j l h₁ h₂ => ?_) r hr
      have := hnode j u 0 (by norm_num) (by omega)
      have := hnode l u 1 (by norm_num) (by omega)
      omega
    · refine hpair _ _ (fun j l h₁ h₂ => ?_) r hr
      have := hnode j u 1 (by norm_num) (by omega)
      have := hnode l u 2 (by norm_num) (by omega)
      omega
    · refine hpair _ _ (fun j l h₁ h₂ => ?_) r hr
      have := hnode j u 0 (by norm_num) (by omega)
      have := hnode l u 2 (by norm_num) (by omega)
      omega
    · refine hpair _ _ (fun j l h₁ h₂ => hg e he (Fin.ext ?_)) r hr
      rw [hnode j e.1 c hc h₁, hnode l e.2 c hc h₂]
  refine ⟨f, hinj, fun r hr => ?_⟩
  obtain ⟨p, q, rfl, hpq⟩ := hrows r hr
  intro j₁ j₂ j₃ h₁₂ h₂₃ h₁ h₃
  rw [getD_pairRow (f j₁).isLt, decide_eq_true_eq] at h₁
  rw [getD_pairRow (f j₃).isLt, decide_eq_true_eq] at h₃
  by_cases he : (f j₁).val = (f j₃).val
  · have h₁₃ : j₁ = j₃ := hinj (Fin.ext he)
    have h₂₁ : j₂ = j₁ := le_antisymm (by rw [h₁₃]; exact h₂₃) h₁₂
    rw [h₂₁, getD_pairRow (f j₁).isLt, decide_eq_true_eq]
    exact h₁
  · exfalso
    rcases h₁ with h₁ | h₁ <;> rcases h₃ with h₃ | h₃
    · exact he (h₁.trans h₃.symm)
    · exact hpq j₁ j₃ h₁ h₃
    · exact hpq j₃ j₁ h₃ h₁
    · exact he (h₁.trans h₃.symm)

/-! ### Polynomial running time -/

open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open UnaryGraph
open UnaryGraphFrames (reframe reframe_correct edgeFrames payload unary)

private def emitRow (r : List Bool) : List Bool := delimit (bitEncode r)

private theorem unary_eq {a b : List Bool → ℕ} (ha : Unary a) (hb : Unary b) :
    IsPolyTime fun x => decide (a x = b x) := by
  simpa only [ne_eq, decide_not, Bool.not_not] using polyNotB (ha.ne hb)

private theorem poly_pairRow {w p q : List Bool → ℕ} (hw : Unary w) (hp : Unary p)
    (hq : Unary q) : IsPolyTime fun x => emitRow (pairRow (w x) (p x) (q x)) := by
  have hi := Unary.length polyFirstFrame
  have hb := IsPolyTime.combine Bool.or (unary_eq hi hp.lift) (unary_eq hi hq.lift)
  have h : IsPolyTime fun x => bitEncode (pairRow (w x) (p x) (q x)) := by
    simp only [pairRow, bitEncode_eq_flatMap, List.flatMap_map, Bool.decide_or]
    refine polyRange hw ?_
    exact (hb.comp polyEncode).comp polyDelimit
  exact h.comp polyDelimit

private theorem poly_nodeRows {w a b : List Bool → ℕ} (hw : Unary w) (ha : Unary a)
    (hb : Unary b) : IsPolyTime fun x => (nodeRows (w x) (a x) (b x)).flatMap emitRow := by
  have hi := Unary.length polyFirstFrame
  have h7 := Unary.const 7
  simp only [nodeRows, List.flatMap_assoc, List.flatMap_map]
  refine polyRange h7 (polyRange h7 ?_)
  exact poly_pairRow hw.lift.lift ((h7.mul ha.lift.lift).add hi.lift) ((h7.mul hb.lift.lift).add hi)

private theorem poly_vertexRows {w v : List Bool → ℕ} (hw : Unary w) (hv : Unary v) :
    IsPolyTime fun x => (vertexRows (w x) (v x)).flatMap emitRow := by
  have h₀ := (Unary.const 3).mul hv
  have h₁ := h₀.add (Unary.const 1)
  have h₂ := h₀.add (Unary.const 2)
  simp only [vertexRows, List.flatMap_append]
  exact polyAppend (poly_nodeRows hw h₀ h₁)
    (polyAppend (poly_nodeRows hw h₁ h₂) (poly_nodeRows hw h₀ h₂))

private theorem poly_edgeRows {w u v : List Bool → ℕ} (hw : Unary w) (hu : Unary u)
    (hv : Unary v) : IsPolyTime fun x => (edgeRows (w x) (u x, v x)).flatMap emitRow := by
  have hc := Unary.length polyFirstFrame
  simp only [edgeRows, List.flatMap_assoc]
  refine polyRange (Unary.const 3) ?_
  exact poly_nodeRows hw.lift (((Unary.const 3).mul hu.lift).add hc)
    (((Unary.const 3).mul hv.lift).add hc)

private theorem poly_allRows {N m : List Bool → ℕ} {u v : List Bool → ℕ → ℕ} (hN : Unary N)
    (hm : Unary m) (hu : Unary fun y => u (afterFrame y) (firstFrame y).length)
    (hv : Unary fun y => v (afterFrame y) (firstFrame y).length) :
    IsPolyTime fun x =>
      bitEncode (allRows (N x) ((List.range (m x)).map fun i => (u x i, v x i))) := by
  have he (l : List (List Bool)) : bitEncode l = l.flatMap emitRow := bitEncode_eq_flatMap l
  have h₁ := hN.add (Unary.const 1)
  have hw := (Unary.const 21).mul h₁
  simp only [he, allRows, List.flatMap_append, List.flatMap_assoc, List.flatMap_map]
  refine polyAppend (polyRange h₁ ?_) (polyRange hm ?_)
  · exact poly_vertexRows hw.lift (Unary.length polyFirstFrame)
  · exact poly_edgeRows hw.lift hu hv

/-! ### Reading the unary graph -/

private def vertexCount (x : List Bool) : ℕ := (firstFrame (reframe none x)).length

private def edgeCount (x : List Bool) : ℕ := (frameMarks (afterFrame (reframe none x))).length

private def edgeAt (x : List Bool) (i : ℕ) : List Bool :=
  frameAt (encodeNat i) (afterFrame (reframe none x))

private def matrixMap (x : List Bool) : List Bool :=
  bitEncode (coloringMatrix (vertexCount x) ((List.range (edgeCount x)).map fun i =>
    ((firstFrame (edgeAt x i)).length, (afterFrame (edgeAt x i)).length)))

private theorem poly_matrixMap : IsPolyTime matrixMap := by
  have hs : IsPolyTime (reframe none) := polyScan _ _ _
  have hfm : IsPolyTime frameMarks := polyScan _ _ _
  have hN : Unary vertexCount := Unary.length (hs.comp polyFirstFrame)
  have hm : Unary edgeCount := Unary.length ((hs.comp polyAfterFrame).comp hfm)
  have he : IsPolyTime fun y => edgeAt (afterFrame y) (firstFrame y).length :=
    polyFrameAt (Unary.length polyFirstFrame).binary ((polyAfterFrame.comp hs).comp polyAfterFrame)
  have h₁ := hN.add (Unary.const 1)
  exact polyPack ((Unary.const 21).mul h₁).binary
    (polyPack (poly_allRows (u := fun x i => (firstFrame (edgeAt x i)).length)
      (v := fun x i => (afterFrame (edgeAt x i)).length) hN hm
      (Unary.length (he.comp polyFirstFrame)) (Unary.length (he.comp polyAfterFrame)))
      ((Unary.const 7).mul h₁).binary)

private theorem matrixMap_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    matrixMap (encodeE n es) = bitEncode (coloringMatrix n es) := by
  have hr := reframe_correct n es
  have hm : edgeCount (encodeE n es) = es.length := by
    rw [edgeCount, hr, afterFrame_delimit, edgeFrames, frameMarks_frames, List.length_replicate,
      List.length_map]
  have hat (i : ℕ) (hi : i < es.length) : edgeAt (encodeE n es) i = payload es[i] := by
    simp only [edgeAt, hr, afterFrame_delimit, frameAt, edgeFrames,
      undelimitBlocks_flatten_delimit, decode_encodeNat]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  have hE : ((List.range es.length).map fun i => ((firstFrame (edgeAt (encodeE n es) i)).length,
      (afterFrame (edgeAt (encodeE n es) i)).length)) = es := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [hat i hi, payload, unary]
  have hN : (unary n).length = n := by simp [unary]
  rw [matrixMap, vertexCount, hr, firstFrame_delimit, hm, hE, hN]

/-- **SAT reduces to CIRCULAR ONES SUBMATRIX.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR14], comment; Booth (1975). -/
public theorem satDec_polyManyOneRed_circularOnesSubmatrix :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec circularOnesSubmatrixDec := by
  refine ⟨matrixMap ∘ reduceCol, isPolyTime_reduceCol.comp poly_matrixMap, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  apply Bool.eq_iff_iff.mpr
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, matrixMap_eq,
    col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb]
  simp only [circularOnesSubmatrixDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨-, g, hg⟩
    obtain ⟨f, hf, hr⟩ := complete (n := n) hg
    exact ⟨⟨fun r hr => length_of_mem_allRows hr, by change 0 < 7 * (n + 1); omega⟩,
      f, hf, fun r h => Or.inl (hr r h)⟩
  · rintro ⟨-, f, hf, hr⟩
    exact ⟨fun e he => ⟨(hb e he).1, (hb e he).2.1⟩, sound hb hf hr⟩

end MetaMathlibExt.Complexity.NPComplete.CircularOnesSubmatrix
