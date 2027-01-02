/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.MatrixGraph
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# Writing the graph of a matrix in polynomial time

The list `verts m n` contains the vertices of `graph B m n`. This module proves that the list and
the table of neighbours can be written in polynomial time (`rawVerts`, `rawNbrs`), when the entries
of the matrix can. The maps are raw polynomial-time in the sense of
`Cslib.Complexity.PolynomialEncoding.PolyRaw`, by the `fun_prop` rules of `PolyRawFunProp`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.MatrixGraph

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Kind

/- A kind is encoded by its position in the list of all kinds. -/
instance instBitstringEncodingKind : BitstringEncoding Kind where
  encode t := bitEncode (kinds.idxOf t)
  decode x := (bitDecode (α := ℕ) x).bind (kinds[·]?)
  decode_encode t := by
    rw [bitDecode_bitEncode]
    cases t <;> rfl

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/- A map that depends on a kind can be treated kind by kind. -/
theorem rawKind {g : α → Kind → β} (h : ∀ t, PolyRaw fun a => g a t) {t : α → Kind}
    (ht : PolyRaw t) : PolyRaw fun a => g a (t a) := by
  have hF (l : List Kind) :
      PolyRaw fun a => l.foldr (fun s b => if t a = s then g a s else b) (g a a0) := by
    induction l with
    | nil => exact h a0
    | cons s l ih => exact .ite_comp (by fun_prop) (h s) ih
  refine (hF kinds).congr fun a => ?_
  cases t a <;> rfl

theorem rawNbrs {B : α → ℕ → ℕ → Bool} {m n : α → ℕ} {v : α → Vtx} (hm : PolyRaw m)
    (hn : PolyRaw n) (hv : PolyRaw v) (hB : PolyRaw fun p : α × ℕ × ℕ => B p.1 p.2.1 p.2.2) :
    PolyRaw fun a => nbrs (B a) (m a) (n a) (v a) := by
  refine rawKind (g := fun a t => nbrs (B a) (m a) (n a) ((v a).1, (v a).2.1, t)) (fun t => ?_)
    (by fun_prop)
  cases t <;> simp only [nbrs] <;> fun_prop

/-! ### The vertices -/

/- The kinds that occur in the cell `(i, j)`. -/
def cellKinds (m i j : ℕ) : List Kind :=
  [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, x0, x1, x2, x3, z0, z1, z2, z3] ++
    ((if i < m then [y0, y1, y2, y3] else []) ++ if j = 0 then [l0, l1, l2, r] else [])

/- All vertices. -/
def verts (m n : ℕ) : List Vtx :=
  (List.range (m + 1)).flatMap fun i => (List.range n).flatMap fun j =>
    (cellKinds m i j).map fun t => (i, j, t)

theorem mem_verts {m n : ℕ} (v : Vtx) : v ∈ verts m n ↔ IsVtx m n v := by
  obtain ⟨i, j, t⟩ := v
  have ht : t ∈ cellKinds m i j ↔
      (t ∈ [y0, y1, y2, y3] → i < m) ∧ (t ∈ [l0, l1, l2, r] → j = 0) := by
    by_cases hi : i < m <;> by_cases hj : j = 0 <;> cases t <;> simp [cellKinds, hi, hj]
  simp [verts, IsVtx, ht]

theorem nodup_verts (m n : ℕ) : (verts m n).Nodup := by
  have hc (i j : ℕ) : (cellKinds m i j).Nodup := by unfold cellKinds; split_ifs <;> decide
  refine List.nodup_flatMap.mpr ⟨fun i _ => List.nodup_flatMap.mpr ⟨fun j _ =>
    (hc i j).map fun s t h => (Prod.mk.inj (Prod.mk.inj h).2).2, ?_⟩, ?_⟩
  · refine List.nodup_range.imp fun {j k} hjk v h h' => hjk ?_
    simp only [List.mem_map] at h h'
    obtain ⟨_, -, rfl⟩ := h
    obtain ⟨_, -, h⟩ := h'
    exact (Prod.mk.inj (Prod.mk.inj h).2).1.symm
  · refine List.nodup_range.imp fun {i k} hik v h h' => hik ?_
    simp only [List.mem_flatMap, List.mem_map] at h h'
    obtain ⟨_, -, _, -, rfl⟩ := h
    obtain ⟨_, -, _, -, h⟩ := h'
    exact (Prod.mk.inj h).1.symm

@[local fun_prop]
private theorem range_length_succ {l : α → List β} (hl : PolyRaw l) :
    PolyRaw fun a => List.range ((l a).length + 1) :=
  (PolyRaw.range_length_comp (l := fun a => 0 :: (l a).map fun _ => 0) (by fun_prop)).congr
    fun a => by simp

/- The numbers of rows and columns are given by the lengths of lists, so that the vertex list has
polynomial length. -/
theorem rawVerts {k : α → List β} {l : α → List γ} (hk : PolyRaw k) (hl : PolyRaw l) :
    PolyRaw fun a => verts (k a).length ((l a).length + 1) := by
  unfold verts cellKinds
  fun_prop

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.MatrixGraph
