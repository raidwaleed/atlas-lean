/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.PackedElimination

/-!
# Families of packed rows

A list of rows records linear measurements of vectors spanning a particular element.
The vectors are witnesses and need not be independent. This allows us to join tables,
transform them by semilinear maps, and discard pivot rows without choosing bases.
-/

@[expose] public section

namespace MathlibExt.LinearAlgebra.PackedElimination

namespace Planes

/-- The first `w` entries of `x`, followed by `y`. -/
def cat (w : ℕ) (x y : Planes) : Planes :=
  (x.map (· &&& (2 ^ w - 1))).add (y.map (· <<< w))

/-- At `i < w` concatenation reads entry `i` of the left operand, by `Nat.testBit_shiftLeft`. -/
theorem get_cat_left {i w : ℕ} (hi : i < w) (x y : Planes) :
    (cat w x y).get i = x.get i := by
  simp [cat, add, map, get, Nat.testBit_shiftLeft, hi, hi.not_ge]

/-- At `i ≥ w` concatenation reads entry `i - w` of the right operand,
by `Nat.testBit_shiftLeft`. -/
theorem get_cat_right {i w : ℕ} (hi : w ≤ i) (x y : Planes) :
    (cat w x y).get i = y.get (i - w) := by
  simp [cat, add, map, get, Nat.testBit_shiftLeft, hi, hi.not_gt]

/-- The all-zero planes. -/
instance instZero : Zero Planes := ⟨⟨0, 0, 0, 0⟩⟩

/-- Pack the first `w` entries of each row into one matrix. -/
def pack (w : ℕ) : List Planes → Planes
  | [] => 0
  | x :: xs => cat w x (pack w xs)

/-- For `i < xs.length` and `j < w`, position `i * w + j` of the packed matrix
reads entry `j` of row `i`. -/
theorem get_pack (xs : List Planes) {w i j : ℕ} (hi : i < xs.length) (hj : j < w) :
    (pack w xs).get (i * w + j) = xs[i].get j := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simpa [pack] using get_cat_left hj x (pack w xs)
    | succ i =>
      rw [pack, Nat.succ_mul, get_cat_right (by omega),
        show i * w + w + j - w = i * w + j by omega, ih (by simpa using hi)]
      rfl

/-- Each entry of the zero planes is zero. -/
theorem get_zero (i : ℕ) : (0 : Planes).get i = 0 := by
  change (Planes.mk 0 0 0 0).get _ = _
  simp [get]
  rfl

/-- Multiply corresponding entries in the two rows. -/
def product (x y : Planes) : Planes := mulWith (· &&& ·) x y

/-- The packed product acts entrywise by `Nat.testBit_and` and `Nat.testBit_xor`. -/
theorem get_product (x y : Planes) (i : ℕ) :
    (product x y).get i = x.get i * y.get i := by
  simp only [get, product, mulWith, Nat.testBit_xor, Nat.testBit_and]
  rfl

/-- Repeat the low `w` entries of a row `n` times. -/
def tile (n w : ℕ) (x : Planes) : Planes := pack w (List.replicate n x)

/-- For positive width `w` and `j < n * w`, entry `j` of the tiled row is entry
`j % w` of the original row. This is `get_pack` for a constant list. -/
theorem get_tile {n w j : ℕ} (x : Planes) (hw : 0 < w) (hj : j < n * w) :
    (tile n w x).get j = x.get (j % w) := by
  have hi : j / w < (List.replicate n x).length := by
    rw [List.length_replicate, Nat.div_lt_iff_lt_mul hw]
    exact hj
  have h := get_pack _ hi (Nat.mod_lt j hw)
  rwa [Nat.div_add_mod', List.getElem_replicate] at h

end Planes

variable {V : Type*} [AddCommGroup V] [Module Scalar V]

/-- A block of linear measurements, using indices strictly below `width`. -/
structure Block (V : Type*) [AddCommGroup V] [Module Scalar V] where
  /-- Number of measurements. -/
  width : ℕ
  /-- Measurement at an index. Values outside the block are ignored. -/
  read : ℕ → V →ₗ[Scalar] Scalar

namespace Block

/-- A row encodes the measurements of a vector within the block. -/
def Fits (b : Block V) (x : Planes) (v : V) : Prop :=
  ∀ j < b.width, b.read j v = x.get j

/-- A list encodes a family whose span contains `v`. -/
def Spans (b : Block V) (xs : List Planes) (v : V) : Prop :=
  ∃ f : ℕ → V, (∀ i (hi : i < xs.length), b.Fits xs[i] (f i)) ∧ v ∈ rowSpan xs.length f

/-- A vector annihilated by all the measurements in the block. -/
def Vanishes (b : Block V) (v : V) : Prop := ∀ j < b.width, b.read j v = 0

/-- The empty block. -/
def empty : Block V := ⟨0, 0⟩

/-- Place `c` immediately after `b`. -/
def join (b c : Block V) : Block V :=
  ⟨b.width + c.width, fun j => if j < b.width then b.read j else c.read (j - b.width)⟩

variable {b c : Block V} {x y : Planes} {v u : V} {xs ys : List Planes}

/-- If both blocks vanish on a vector, their concatenation vanishes on it. -/
theorem Vanishes.join (hb : b.Vanishes v) (hc : c.Vanishes v) : (b.join c).Vanishes v := by
  intro j hj
  change j < b.width + c.width at hj
  simp only [Block.join]
  split
  · exact hb j ‹_›
  · exact hc _ (by omega)

/-- Concatenating two encodings of the same vector records the joined measurements. -/
theorem Fits.cat (hb : b.Fits x v) (hc : c.Fits y v) :
    (b.join c).Fits (Planes.cat b.width x y) v := by
  intro j hj
  change j < b.width + c.width at hj
  simp only [join]
  split
  · rename_i h
    rw [Planes.get_cat_left h, hb j h]
  · rw [Planes.get_cat_right (by omega), hc _ (by omega)]

/-- Only zero can be spanned by an empty list. -/
theorem Spans.nil (h : b.Spans [] v) : v = 0 := by
  obtain ⟨f, _, hv⟩ := h
  have hz : rowSpan 0 f ≤ ⊥ := Submodule.span_le.mpr (by simp)
  exact hz hv

/-- A single encoding spans every scalar multiple of the encoded vector. -/
theorem Fits.singleton (h : b.Fits x v) (a : Scalar) : b.Spans [x] (a • v) := by
  refine ⟨fun _ => v, ?_, Submodule.smul_mem _ a (Submodule.subset_span ⟨0, ?_, rfl⟩)⟩
  · intro i hi
    obtain rfl : i = 0 := by simp at hi; omega
    exact h
  · exact Nat.zero_lt_one

/-- Concatenating lists of rows preserves representations of sums. -/
theorem Spans.append (hx : b.Spans xs v) (hy : b.Spans ys u) :
    b.Spans (xs ++ ys) (v + u) := by
  obtain ⟨f, hf, hv⟩ := hx
  obtain ⟨g, hg, hu⟩ := hy
  let a (i : ℕ) := if i < xs.length then f i else g (i - xs.length)
  refine ⟨a, ?_, Submodule.add_mem _ ?_ ?_⟩
  · intro i hi
    by_cases h : i < xs.length
    · rw [List.getElem_append_left h]
      simpa [a, h] using hf i h
    · rw [List.getElem_append_right (by omega)]
      simpa [a, h] using hg (i - xs.length) (by simp at hi; omega)
  · refine Submodule.span_mono ?_ hv
    rintro _ ⟨i, hi, rfl⟩
    change i < xs.length at hi
    exact ⟨i, Set.mem_Iio.mpr (by simp; omega), by simp [a, hi]⟩
  · refine Submodule.span_mono ?_ hu
    rintro _ ⟨i, hi, rfl⟩
    change i < ys.length at hi
    exact ⟨xs.length + i, Set.mem_Iio.mpr (by simp [hi]), by simp [a]⟩

/-- If a row operation realizes a semilinear map on encoded vectors, it also realizes
that map on every vector they span. -/
theorem Spans.map {σ : Scalar →+* Scalar} (h : b.Spans xs v)
    (f : V →ₛₗ[σ] V) (op : Planes → Planes)
    (hf : ∀ x w, b.Fits x w → c.Fits (op x) (f w)) : c.Spans (xs.map op) (f v) := by
  obtain ⟨g, hg, hv⟩ := h
  refine ⟨fun i => f (g i), ?_, ?_⟩
  · intro i hi
    rw [List.getElem_map]
    exact hf _ _ (hg i _)
  · rw [List.length_map]
    induction hv using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨i, hi, rfl⟩ := hm
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a _ _ hx => rw [LinearMap.map_smulₛₗ]; exact Submodule.smul_mem _ _ hx

end Block

/-- Eliminate with `q` constrained columns and `s` output columns. Keep unmarked rows
in order, retaining only the output columns. -/
def eliminate (q s k code : ℕ) (xs : List Planes) : Option (List Planes) := do
  let (y, dead) ← run xs.length (q + s) q k code (Planes.pack (q + s) xs) 0
  let idx := (List.range xs.length).filter fun i => !dead.testBit i
  return idx.map fun i => y.slice (i * (q + s) + q) s

/-- If the encoded vectors span `v`, the first block vanishes on `v`, and elimination
succeeds with that block constrained, the output encodes a family still spanning `v`
with the second block of measurements. -/
theorem eliminate_spans {b c : Block V} {v : V} {xs ys : List Planes} {k code : ℕ}
    (h : (b.join c).Spans xs v) (hb : b.Vanishes v)
    (he : eliminate b.width c.width k code xs = some ys) : c.Spans ys v := by
  obtain ⟨f, hf, hv⟩ := h
  let w := b.width + c.width
  have hx : Records xs.length w (Planes.pack w xs) (b.join c).read f := by
    intro i hi j hj
    rw [Planes.get_pack xs hi hj]
    exact hf _ hi j hj
  unfold eliminate at he
  cases hr : run xs.length w b.width k code (Planes.pack w xs) 0 with
  | none => simp [w] at hr; simp [hr] at he
  | some p =>
    obtain ⟨y, dead⟩ := p
    obtain ⟨g, hg, hd, hs⟩ := run_span (Nat.le_add_right _ _) hx (by simp) hr
    have hv' := hs v hv (by
      intro j hj
      simpa [Block.join, hj] using hb j hj)
    let idx := (List.range xs.length).filter fun i => !dead.testBit i
    have he' : idx.map (fun i => y.slice (i * w + b.width) c.width) = ys := by
      dsimp only [w] at hr
      simpa [idx, w, hr] using he
    subst ys
    refine ⟨fun i => g (idx[i]?.getD 0), ?_, ?_⟩
    · intro i hi j hj
      have hi' : i < idx.length := by simpa using hi
      have hm := List.mem_filter.mp (show idx[i] ∈ idx from List.getElem_mem hi')
      have hrow := hg _ (List.mem_range.mp hm.1) (b.width + j) (Nat.add_lt_add_left hj _)
      rw [List.getElem_map, Planes.get_slice _ _ hj, Nat.add_assoc, ← hrow]
      simp [Block.join, List.getElem?_eq_getElem hi', Nat.not_lt_of_ge (Nat.le_add_right b.width j)]
    · rw [List.length_map]
      refine (show rowSpan xs.length g ≤ _ from Submodule.span_le.mpr ?_) hv'
      rintro _ ⟨i, hi, rfl⟩
      by_cases hbit : dead.testBit i = true
      · rw [hd i hi hbit]
        exact Submodule.zero_mem _
      · have hm : i ∈ idx := List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simp [hbit]⟩
        obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hm
        exact Submodule.subset_span ⟨j, hj, by simp [List.getElem?_eq_getElem hj, hji]⟩

end MathlibExt.LinearAlgebra.PackedElimination
