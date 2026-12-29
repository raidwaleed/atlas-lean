/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.FourBitField
public import MathlibExt.NumberTheory.CoveringSystem.TrifonovCovering
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring

/-!
# Packed row elimination

For positive width `w`, a matrix uses four natural numbers, one for each binary
coordinate in the field of sixteen elements. Bit `r * w + j` belongs to row `r`, column `j`.
Masking a column leaves one bit per block. Multiplying such a column by a row of width
`w` forms a binary outer product, since each base-`2 ^ w` digit is zero or one.

Pivot instructions specify a row, a column, and a normalizing scalar. Each step checks
the normalization, then adds a multiple of the normalized row to every row, including
the pivot row itself. The span argument also applies to vectors represented by only
some of their linear measurements.
-/

@[expose] public section

namespace MathlibExt.LinearAlgebra.PackedElimination

/-- With positive width `w`, `TrifonovCovering.periodicMask` sets the first bit of each
of the first `n` blocks of width `w`. -/
abbrev mask (n w : ℕ) : ℕ := MetaMathlibExt.TrifonovCovering.periodicMask w n

private theorem column_step {w : ℕ} (hw : 0 < w) (x n : ℕ) :
    x &&& mask (n + 1) w = 2 ^ w * (x / 2 ^ w &&& mask n w) + x % 2 := by
  have hp := Nat.one_lt_two_pow (show w ≠ 0 by omega)
  rw [mask, MetaMathlibExt.TrifonovCovering.periodicMask_succ hw n,
    ← Nat.div_add_mod (x &&& (2 ^ w * mask n w + 1)) (2 ^ w),
    Nat.and_div_two_pow, Nat.and_mod_two_pow, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt hp, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hp,
    Nat.and_one_is_mod, Nat.mod_mod_of_dvd _ (dvd_pow_self _ hw.ne')]

private theorem testBit_outer {n w r j : ℕ} (hr : r < n) (hj : j < w) (x y : ℕ) :
    ((x &&& mask n w) * (y &&& (2 ^ w - 1))).testBit (r * w + j) =
      (x.testBit (r * w) && y.testBit j) := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  induction n generalizing x r with
  | zero => omega
  | succ n ih =>
    have h : x % 2 * (y % 2 ^ w) < 2 ^ w := by
      have hy := Nat.mod_lt y (Nat.two_pow_pos w)
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, hy]
    rw [column_step (by omega), add_mul, mul_assoc, Nat.testBit_two_pow_mul_add _ h]
    cases r with
    | zero =>
      rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [hj, e]
    | succ r =>
      rw [Nat.succ_mul, ite_eq_right (by omega), show r * w + w + j - w = r * w + j by omega,
        ih (by omega), Nat.testBit_div_two_pow]

/-- Four packed binary coordinates, in the order of the coefficients of `Scalar`. -/
structure Planes where
  /-- Constant bits. -/
  a : ℕ
  /-- Linear bits. -/
  b : ℕ
  /-- Quadratic bits. -/
  c : ℕ
  /-- Cubic bits. -/
  d : ℕ
  deriving DecidableEq

namespace Planes

/-- The entry at a given bit position. -/
def get (x : Planes) (i : ℕ) : Scalar :=
  ⟨x.a.testBit i, x.b.testBit i, x.c.testBit i, x.d.testBit i⟩

/-- Apply one operation to each plane. -/
def map (f : ℕ → ℕ) (x : Planes) : Planes :=
  ⟨f x.a, f x.b, f x.c, f x.d⟩

/-- Componentwise field addition. -/
def add (x y : Planes) : Planes :=
  ⟨x.a ^^^ y.a, x.b ^^^ y.b, x.c ^^^ y.c, x.d ^^^ y.d⟩

/-- Convolve the four planes with a binary operation and reduce using `z⁴ = z + 1`. -/
def mulWith (f : ℕ → ℕ → ℕ) (x y : Planes) : Planes :=
  let t₀ := f x.a y.a
  let t₁ := f x.a y.b ^^^ f x.b y.a
  let t₂ := f x.a y.c ^^^ f x.b y.b ^^^ f x.c y.a
  let t₃ := f x.a y.d ^^^ f x.b y.c ^^^ f x.c y.b ^^^ f x.d y.a
  let t₄ := f x.b y.d ^^^ f x.c y.c ^^^ f x.d y.b
  let t₅ := f x.c y.d ^^^ f x.d y.c
  let t₆ := f x.d y.d
  ⟨t₀ ^^^ t₄, t₁ ^^^ t₄ ^^^ t₅, t₂ ^^^ t₅ ^^^ t₆, t₃ ^^^ t₆⟩

/-- Multiply all entries by the same scalar. -/
def scale (b : Scalar) (y : Planes) : Planes :=
  mulWith (· * ·) ⟨b.a.toNat, b.b.toNat, b.c.toNat, b.d.toNat⟩ y

/-- Extract `w` consecutive entries starting at bit `s`. -/
def slice (x : Planes) (s w : ℕ) : Planes := x.map fun a => (a >>> s) &&& (2 ^ w - 1)

/-- In an `n` by `w` matrix add to row `r` the first `w` entries of `v` scaled
by the entry at position `r * w + c` of `x`. For `c < w` this reads column `c`. -/
def update (x : Planes) (n w c : ℕ) (v : Planes) : Planes :=
  x.add (mulWith (· * ·) (x.map fun a => (a >>> c) &&& mask n w) (v.map (· &&& (2 ^ w - 1))))

/-- Addition acts entry by entry, by `Nat.testBit_xor`. -/
theorem get_add (x y : Planes) (i : ℕ) : (x.add y).get i = x.get i + y.get i := by
  simp only [add, get, Nat.testBit_xor]
  rfl

private theorem bit_scale (b : Bool) (x i : ℕ) :
    (b.toNat * x).testBit i = (b && x.testBit i) := by
  cases b <;> simp

/-- Scaling acts entry by entry, using `Nat.testBit_xor` for addition. -/
theorem get_scale (b : Scalar) (y : Planes) (i : ℕ) :
    (scale b y).get i = b * y.get i := by
  simp only [get, scale, mulWith, Nat.testBit_xor, bit_scale]
  rfl

/-- For `j < w`, position `j` of the slice reads position `s + j` of the original planes
by `Nat.testBit_shiftRight` and masking. -/
theorem get_slice (x : Planes) (s : ℕ) {w j : ℕ} (hj : j < w) :
    (x.slice s w).get j = x.get (s + j) := by
  simp [get, slice, map, Nat.testBit_shiftRight, hj]

/-- Within an `n` by `w` matrix the packed update adds `v` times the entry at offset `c`
from the start of the row. -/
theorem get_update (x : Planes) (v : Planes) {n w r j : ℕ} (c : ℕ) (hr : r < n) (hj : j < w) :
    (x.update n w c v).get (r * w + j) =
      x.get (r * w + j) + x.get (r * w + c) * v.get j := by
  rw [update, get_add]
  congr 1
  simp only [get, mulWith, map, Nat.testBit_xor, testBit_outer hr hj,
    Nat.testBit_shiftRight, Nat.add_comm c]
  rfl

end Planes

/-- A pivot guide uses 24 bits per step, lowest step first. Bits 0 to 9 give the row,
bits 10 to 19 the column, and bits 20 to 23 the scalar. Each step requires a row below `n`,
a column below `q`, and a scaled pivot entry equal to one. On success the checker
returns the final matrix and the initial set of marks extended by the pivot rows. -/
def run (n w q : ℕ) : ℕ → ℕ → Planes → ℕ → Option (Planes × ℕ)
  | 0, _, x, dead => some (x, dead)
  | k + 1, code, x, dead =>
    let r := code &&& 1023
    let c := (code >>> 10) &&& 1023
    let b := Scalar.decode (code >>> 20)
    let v := Planes.scale b (x.slice (r * w) w)
    if r < n ∧ c < q ∧ v.get c = 1 then
      run n w q k (code >>> 24) (x.update n w c v) (dead ||| (1 <<< r))
    else none

variable {V : Type*} [AddCommGroup V] [Module Scalar V]

/-- Span of the first `n` vectors in a family. -/
def rowSpan (n : ℕ) (f : ℕ → V) : Submodule Scalar V :=
  Submodule.span Scalar (f '' Set.Iio n)

/-- The first `w` measurements of each of the first `n` vectors form the packed matrix `x`. -/
def Records (n w : ℕ) (x : Planes) (l : ℕ → V →ₗ[Scalar] Scalar) (f : ℕ → V) : Prop :=
  ∀ i < n, ∀ j < w, l j (f i) = x.get (i * w + j)

private theorem pivot {n w r c : ℕ} {x : Planes} {l : ℕ → V →ₗ[Scalar] Scalar} {f : ℕ → V}
    (hx : Records n w x l f) (hr : r < n) (hc : c < w) (b : Scalar)
    (hv : (Planes.scale b (x.slice (r * w) w)).get c = 1) :
    ∃ g : ℕ → V, Records n w (x.update n w c (Planes.scale b (x.slice (r * w) w))) l g ∧
      g r = 0 ∧ (∀ i, f i = 0 → g i = 0) ∧
      ∀ z ∈ rowSpan n f, l c z = 0 → z ∈ rowSpan n g := by
  let u : V →ₗ[Scalar] V := LinearMap.id - (l c).smulRight (b • f r)
  have hu (y : V) : u y = y - l c y • b • f r := rfl
  refine ⟨fun i => u (f i), ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    dsimp only
    rw [hu, map_sub, map_smul, map_smul, hx i hi j hj, hx i hi c hc, hx r hr j hj,
      Planes.get_update _ _ _ hi hj, Planes.get_scale, Planes.get_slice _ _ hj, sub_eq_add_neg]
    rfl
  · rw [Planes.get_scale, Planes.get_slice _ _ hc, ← hx r hr c hc] at hv
    dsimp only
    rw [hu, smul_smul, mul_comm, hv, one_smul, sub_self]
  · intro i h
    dsimp only
    rw [h, map_zero]
  · intro z hz h
    have hm : z ∈ Submodule.map u (rowSpan n f) :=
      Submodule.mem_map.mpr ⟨z, hz, by rw [hu, h, zero_smul, sub_zero]⟩
    rwa [rowSpan, Submodule.map_span, Set.image_image] at hm

/-- Suppose `q ≤ w`, the first `w` measurements of the first `n` vectors are recorded
in `x`, and each initially marked vector among those `n` is zero. A successful run
records a new family with zeros on all marked rows of index below `n`. Its span contains
every vector in the original span on which the first `q` measurements vanish. -/
theorem run_span {n w q k code dead dead' : ℕ} {x y : Planes}
    {l : ℕ → V →ₗ[Scalar] Scalar} {f : ℕ → V}
    (hq : q ≤ w) (hx : Records n w x l f)
    (hd : ∀ i < n, dead.testBit i → f i = 0)
    (h : run n w q k code x dead = some (y, dead')) :
    ∃ g : ℕ → V, Records n w y l g ∧ (∀ i < n, dead'.testBit i → g i = 0) ∧
      ∀ z ∈ rowSpan n f, (∀ j < q, l j z = 0) → z ∈ rowSpan n g := by
  induction k generalizing x f dead code with
  | zero =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨f, hx, hd, fun _ hz _ => hz⟩
  | succ k ih =>
    simp only [run] at h
    split at h
    · rename_i cond
      obtain ⟨hr, hc, hv⟩ := cond
      obtain ⟨g, hg, hgr, hg0, hspan⟩ := pivot hx hr (hc.trans_le hq) _ hv
      have hdg : ∀ i < n, (dead ||| (1 <<< (code &&& 1023))).testBit i → g i = 0 := by
        intro i hi hi'
        simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
          Bool.or_eq_true, decide_eq_true_eq] at hi'
        rcases hi' with e | rfl
        · exact hg0 i (hd i hi e)
        · exact hgr
      obtain ⟨g', hg', hd', hs⟩ := ih hg hdg h
      exact ⟨g', hg', hd', fun z hz hz' => hs z (hspan z hz (hz' _ hc)) hz'⟩
    · contradiction

end MathlibExt.LinearAlgebra.PackedElimination
