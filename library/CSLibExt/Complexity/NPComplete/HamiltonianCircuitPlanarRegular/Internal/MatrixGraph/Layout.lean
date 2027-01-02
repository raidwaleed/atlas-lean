/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.MatrixGraph
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.ThreeOrders

/-!
# The graph of a matrix is planar

The vertices are laid out in columns, as `exists_isThreeOrder_of_columns` asks. A cell is seven
columns wide, and the vertices of a row have thirty different depths.

Every edge but one per column of the matrix joins two vertices in the same column or in neighbouring
ones, and the column of its lower end has no vertex between them (`Clear`). A third vertex is then
above both ends, on the right of both or on the left of both (`sep_of_clear`). Since this only
depends on the kinds of the two ends and on the position of their cells relative to each other, it
is a finite check (`clear_of_mem_nbrs`). The exception is the edge between `b0` and `b1` in the last
row. It spans four columns, but in these columns nothing is below it (`sep_last`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.MatrixGraph

open Kind

/-! ### The layout -/

/- The column of a vertex inside its cell. -/
private def col : Kind → ℤ
  | l1 | l2 => -1
  | b0 | x0 | y0 | l0 | r => 0
  | a0 | x1 | y1 => 1
  | a1 | x2 | y2 => 2
  | a2 | b1 | x3 | y3 => 3
  | a3 | b2 | z0 | z1 | z2 | z3 => 4
  | a4 | b3 | b4 => 5
  | a5 | a6 | b5 => 6
  | a7 => 7

/- The kinds in a row, from top to bottom. -/
private def layers : List Kind := [a5, l0, a7, a6, r, a2, a3, a0, a1, l1, x1, a4, z3, x2, x0, b5,
  b4, x3, z2, z1, z0, b1, b0, l2, b2, y1, y0, y2, y3, b3]

/- The depth of a vertex inside its row. -/
private def depth (t : Kind) : ℤ := layers.idxOf t

private theorem depth_range (t : Kind) : 0 ≤ depth t ∧ depth t < 30 := by cases t <;> decide

private theorem depth_injective {s t : Kind} (h : depth s = depth t) : s = t :=
  (List.idxOf_inj (show s ∈ layers by cases s <;> decide)).mp (Int.ofNat_inj.mp h)

/- The column of the matrix in which a vertex is drawn: the right end of a track gets its own. -/
private def cell (n : ℕ) (v : Vtx) : ℤ := if v.2.2 = r then n else v.2.1

/- The column of a vertex in the layout. -/
private def xCoord (n : ℕ) (v : Vtx) : ℤ := 7 * cell n v + col v.2.2

/- The depth of a vertex in the layout. -/
private def yCoord (v : Vtx) : ℤ := 30 * v.1 + depth v.2.2

variable {B : ℕ → ℕ → Bool} {m n : ℕ} {u v w : Vtx}

private theorem eq_of_coords (hu : IsVtx m n u) (hv : IsVtx m n v) (hx : xCoord n u = xCoord n v)
    (hy : yCoord u = yCoord v) : u = v := by
  obtain ⟨i, j, s⟩ := u
  obtain ⟨k, l, t⟩ := v
  simp only [xCoord, yCoord, cell] at hx hy
  have hs := depth_range s
  have ht := depth_range t
  obtain rfl : s = t := depth_injective (by omega)
  obtain rfl : i = k := by omega
  have hu := hu.2.2.2
  have hv := hv.2.2.2
  dsimp only at hu hv
  grind

/- The leftmost column contains only `l1` and `l2`. -/
private theorem xCoord_eq_neg_one (hv : IsVtx m n v) : xCoord n v = -1 ↔ col v.2.2 = -1 := by
  obtain ⟨i, j, t⟩ := v
  have h := hv.2.2.2
  cases t <;> simp [xCoord, cell, col] at h ⊢ <;> omega

/- The vertex `w` is above both ends of the edge `uv`, on the right of both or on the left of
both. -/
private def Sep (n : ℕ) (u v w : Vtx) : Prop :=
  (yCoord w < yCoord u ∧ yCoord w < yCoord v) ∨
  ((xCoord n u < xCoord n w ∨ xCoord n u = xCoord n w ∧ yCoord u < yCoord w) ∧
    (xCoord n v < xCoord n w ∨ xCoord n v = xCoord n w ∧ yCoord v < yCoord w)) ∨
  ((xCoord n w < xCoord n u ∨ xCoord n u = xCoord n w ∧ yCoord u < yCoord w) ∧
    (xCoord n w < xCoord n v ∨ xCoord n v = xCoord n w ∧ yCoord v < yCoord w))

private theorem Sep.symm (h : Sep n u v w) : Sep n v u w := h.imp And.symm (.imp And.symm And.symm)

/-! ### The edges between neighbouring columns -/

/- Let an edge go from the kind `s` down to the kind `t`, `a` rows below and `b` cells to the right.
Its ends are in the same column or in neighbouring ones, and no vertex in the column of the lower
end is between them. -/
private def Clear (s t : Kind) (a b : ℤ) : Prop :=
  (-1 ≤ 7 * b + col t - col s ∧ 7 * b + col t - col s ≤ 1) ∧ a ≤ 1 ∧ depth s < 30 * a + depth t ∧
    ∀ w ∈ kinds, ∀ k ∈ [(0 : ℤ), 1], (col w - col t) % 7 = 0 → (col w = -1 ↔ col t = -1) →
      30 * k + depth w ≤ depth s ∨ 30 * a + depth t ≤ 30 * k + depth w

private instance instDecidableClear (s t : Kind) (a b : ℤ) : Decidable (Clear s t a b) := by
  unfold Clear; infer_instance

private theorem sep_of_clear (hu : IsVtx m n u) (hv : IsVtx m n v) (hw : IsVtx m n w) {a b : ℤ}
    (ha : (v.1 : ℤ) = u.1 + a) (hb : cell n v = cell n u + b) (h : Clear u.2.2 v.2.2 a b)
    (hwu : w ≠ u) (hwv : w ≠ v) : Sep n u v w := by
  obtain ⟨hc, ha', hd, h⟩ := h
  have hwu : ¬(xCoord n w = xCoord n u ∧ yCoord w = yCoord u) :=
    fun e => hwu (eq_of_coords hw hu e.1 e.2)
  have hwv : ¬(xCoord n w = xCoord n v ∧ yCoord w = yCoord v) :=
    fun e => hwv (eq_of_coords hw hv e.1 e.2)
  have hv := xCoord_eq_neg_one hv
  have hw := xCoord_eq_neg_one hw
  have ru := depth_range u.2.2
  have rv := depth_range v.2.2
  have rw' := depth_range w.2.2
  have ew : depth w.2.2 = depth u.2.2 → col w.2.2 = col u.2.2 := fun e => by rw [depth_injective e]
  simp only [Sep, xCoord, yCoord, ha, hb] at *
  by_cases hx : 7 * cell n w + col w.2.2 = 7 * (cell n u + b) + col v.2.2
  · have h₀ := h _ (mem_kinds w.2.2) 0 (by simp) (by omega) (by omega)
    have h₁ := h _ (mem_kinds w.2.2) 1 (by simp) (by omega) (by omega)
    clear h hv hw
    omega
  · omega

/- The finite check, for the edges listed at one of the two colour classes. -/
private theorem clear_of_mem_nbrs (hc : color u.2.2 = true) (hu : IsVtx m n u)
    (h : v ∈ nbrs B m n u) :
    (∃ j, u = (m, j, b1) ∧ v = (m, j, b0)) ∨
      ∃ a b : ℤ, (v.1 : ℤ) = u.1 + a ∧ cell n v = cell n u + b ∧
        (Clear u.2.2 v.2.2 a b ∨ Clear v.2.2 u.2.2 (-a) (-b)) := by
  obtain ⟨i, j, t⟩ := u
  replace hu := hu.2.2.2
  dsimp only at hc hu
  cases t <;> first
    | exact absurd hc (by decide)
    | (simp only [nbrs] at h
       (try split_ifs at h) <;> simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        or_true, forall_const, false_imp_iff] at h hu <;> casesm* _ ∨ _, _ ∧ _) <;>
      subst_vars
  all_goals
    dsimp only
    first
      | exact .inl ⟨j, rfl, rfl⟩
      | exact .inr ⟨0, 0, by omega, by simp [cell], by decide⟩
      | exact .inr ⟨0, 1, by omega, by simp [cell], by decide⟩
      | exact .inr ⟨1, 0, by omega, by simp [cell], by decide⟩
      | exact .inr ⟨-1, 0, by omega, by simp [cell], by decide⟩

/-! ### The last edge of a column -/

private theorem sep_last {j : ℕ} (hw : IsVtx m n w) (h₀ : w ≠ (m, j, b0)) (h₁ : w ≠ (m, j, b1)) :
    Sep n (m, j, b1) (m, j, b0) w := by
  obtain ⟨k, l, s⟩ := w
  obtain ⟨hk, -, hy, -⟩ := hw
  have hs : s ∈ [y0, y1, y2, y3] ∨ s = b0 ∨ s = b1 ∨ 3 < col s % 7 ∨ depth s < 21 := by
    cases s <;> decide
  have e₀ : depth b0 = 22 := by decide
  have e₁ : depth b1 = 21 := by decide
  have ds := depth_range s
  have h₀ : s = b0 → ¬(k = m ∧ l = j) := by rintro rfl ⟨rfl, rfl⟩; exact h₀ rfl
  have h₁ : s = b1 → ¬(k = m ∧ l = j) := by rintro rfl ⟨rfl, rfl⟩; exact h₁ rfl
  have hl : s ≠ r → cell n (k, l, s) = l := fun h => ite_eq_right h
  dsimp only at hk hy
  simp only [Sep, xCoord, yCoord, show cell n (m, j, b0) = j from rfl,
    show cell n (m, j, b1) = j from rfl, show col b0 = 0 from rfl, show col b1 = 3 from rfl, e₀, e₁]
  rcases hs with h | rfl | rfl | h | h
  · have := hy h
    omega
  · have := h₀ rfl
    have := hl (by decide)
    simp only [show col b0 = 0 from rfl]
    omega
  · have := h₁ rfl
    have := hl (by decide)
    simp only [show col b1 = 3 from rfl]
    omega
  all_goals omega

/-! ### Planarity -/

variable {hB : ∀ i j, B i j = true → i < m}

theorem graph_orders : ∃ r : Fin 3 → _ → ℕ, IsThreeOrder (graph B m n hB) r := by
  refine exists_isThreeOrder_of_columns (fun v => xCoord n v.1) (fun v => yCoord v.1)
    (fun u v hx hy => Subtype.ext (eq_of_coords u.2 v.2 hx hy)) fun u v w h hu hv => ?_
  have key {u v : {v // IsVtx m n v}} (h : (graph B m n hB).Adj u v) (hu : w ≠ u) (hv : w ≠ v)
      (hc : color u.1.2.2 = true) : Sep n u.1 v.1 w.1 := by
    have hu := fun e => hu (Subtype.ext e)
    have hv := fun e => hv (Subtype.ext e)
    rcases clear_of_mem_nbrs hc u.2 h with ⟨j, eu, ev⟩ | ⟨a, b, ha, hb, hs | hs⟩
    · rw [eu, ev]
      exact sep_last w.2 (fun e => hv (e.trans ev.symm)) fun e => hu (e.trans eu.symm)
    · exact sep_of_clear u.2 v.2 w.2 ha hb hs hu hv
    · exact (sep_of_clear v.2 u.2 w.2 (by omega) (by omega) hs hv hu).symm
  cases hc : color u.1.2.2 with
  | true => exact key h hu hv hc
  | false => exact (key h.symm hv hu (by rw [color_of_mem_nbrs h, hc]; rfl)).symm

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.MatrixGraph
