/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.FrobeniusJets
public import MathlibExt.LinearAlgebra.PackedRows

/-!
# Packing two consecutive Taylor layers

Use the same ten points for all degrees. Within each total degree, put coefficients
of the same parity together, and order each such group recursively. The entries
are grouped into blocks of ten, one block per pair of exponents and one entry per point.

For a prescribed order `m`, a nonterminal table records the Taylor layers of degrees
`m` and `m + 1`. The next table uses four families of lower layers, one per parity
of the original monomials. When expanding from order `k`, we may omit the odd-odd
coefficients of degree `2 k` from the tests. This is enough to keep a representation
of every solution.
-/

@[expose] public section

namespace MathlibExt.LinearAlgebra.PackedElimination.Jets

/-- Packed first coordinates of the ten points. -/
def xp : Planes := ⟨22, 190, 975, 1014⟩

/-- Packed second coordinates of the ten points. -/
def yp : Planes := ⟨590, 571, 616, 938⟩

/-- The configuration used for the finite interpolation calculations. -/
def points (i : Fin 10) (j : Fin 2) : Scalar :=
  if j = 0 then xp.get i else yp.get i

/-- Number of entries of the layer of degree `k`. -/
def size (k : ℕ) : ℕ := (k + 1) * 10

/-- Double each exponent and add the given offsets. -/
def parity (e f : ℕ) (p : ℕ × ℕ) := (2 * p.1 + e, 2 * p.2 + f)

/-- Exponents in layer `s` at column `j`, ordered recursively by parity. -/
def powers (s j : ℕ) : ℕ × ℕ :=
  if s = 0 then (0, 0)
  else if s % 2 = 1 then
    if j < size (s / 2) then parity 0 1 (powers (s / 2) j)
    else parity 1 0 (powers (s / 2) (j - size (s / 2)))
  else
    if j < size (s / 2) then parity 0 0 (powers (s / 2) j)
    else parity 1 1 (powers (s / 2 - 1) (j - size (s / 2)))
termination_by s

private theorem powers_sum (s j : ℕ) : (powers s j).1 + (powers s j).2 = s := by
  induction s using Nat.strong_induction_on generalizing j with
  | ind s ih =>
    rw [powers]
    split
    · simp [*]
    split <;> split <;> simp only [parity]
    · have := ih (s / 2) (by omega) j
      omega
    · have := ih (s / 2) (by omega) (j - size (s / 2))
      omega
    · have := ih (s / 2) (by omega) j
      omega
    · have := ih (s / 2 - 1) (by omega) (j - size (s / 2))
      omega

private def pt (j : ℕ) : Fin 10 := ⟨j % 10, by omega⟩

/-- The Taylor measurements of total degree `s` in recursive parity order. -/
noncomputable def layer (s : ℕ) : Block Poly :=
  ⟨size s, fun j => planeJet (points (⟨j % 10, by omega⟩)) (powers s j).1 (powers s j).2⟩

private noncomputable def group (k e f : ℕ) : Block Poly :=
  ⟨size k, fun j =>
    planeJet (points (pt j)) (2 * (powers k j).1 + e) (2 * (powers k j).2 + f)⟩

private theorem pt_sub {k j : ℕ} (h : size k ≤ j) : pt (j - size k) = pt j := by
  apply Fin.ext
  change (j - size k) % 10 = j % 10
  unfold size at *
  omega

private theorem odd (k : ℕ) : layer (2 * k + 1) = (group k 0 1).join (group k 1 0) := by
  dsimp only [layer, Block.join, group]
  congr 1
  · unfold size
    omega
  · funext j
    rw [powers, ite_eq_right (by omega), ite_eq_left (by omega),
      show (2 * k + 1) / 2 = k by omega]
    split
    · rfl
    · rw [pt_sub (by omega)]
      rfl

private theorem even (k : ℕ) :
    layer (2 * k + 2) = (group (k + 1) 0 0).join (group k 1 1) := by
  dsimp only [layer, Block.join, group]
  congr 1
  · unfold size
    omega
  · funext j
    rw [powers, ite_eq_right (by omega), ite_eq_right (by omega),
      show (2 * k + 2) / 2 = k + 1 by omega, Nat.add_sub_cancel]
    split
    · rfl
    · rw [pt_sub (by omega)]
      rfl

private theorem layer_zero : layer 0 = group 0 0 0 := by
  dsimp only [layer, group]
  congr 1
  funext j
  rw [powers, ite_eq_left rfl]
  rfl

/-- The block formed by two consecutive Taylor layers, starting in degree `s`. -/
noncomputable def layers (s : ℕ) := (layer s).join (layer (s + 1))

/-- For `a, b, e, f < 2`, form the parity `(e, f)` part of the lift from layer `k`.
Return zero if `a < e` or `b < f`. Otherwise square the entries and multiply by
the remaining coordinate factors. -/
def part (k a b e f : ℕ) (v : Planes) : Planes :=
  if a < e ∨ b < f then 0 else
    let p := v.product v
    let u := if e < a then (xp.tile (k + 1) 10).product p else p
    if f < b then (yp.tile (k + 1) 10).product u else u

private theorem part_fits {k a b e f : ℕ} (ha : a < 2) (hb : b < 2) (he : e < 2) (hf : f < 2)
    {v : Planes} {g : Poly} (h : (layer k).Fits v g) :
    (group k e f).Fits (part k a b e f v) (lift a b g) := by
  intro j hj
  change j < (k + 1) * 10 at hj
  change planeJet (points (pt j)) (2 * (powers k j).1 + e) (2 * (powers k j).2 + f)
    (lift a b g) = _
  have hv : planeJet (points (pt j)) (powers k j).1 (powers k j).2 g = v.get j := h j hj
  rw [jet_lift ha hb he hf, hv]
  unfold part
  by_cases h₀ : a < e ∨ b < f
  · simp [h₀, Planes.get_zero]
  · have hx : (xp.tile (k + 1) 10).get j = points (pt j) 0 :=
      Planes.get_tile _ (by decide) hj
    have hy : (yp.tile (k + 1) 10).get j = points (pt j) 1 :=
      Planes.get_tile _ (by decide) hj
    by_cases h₁ : e < a <;> by_cases h₂ : f < b <;>
      simp [h₀, h₁, h₂, Planes.get_product, hx, hy, sq]

/-- Construct the Taylor row of `X^a Y^b g²` from the two layers of `g` starting at `k`.
First come the tests below order `m`, then the two layers starting at `m`.
Use `m = 0` with `k = 0`, or `m = 2k + 1` or `2k + 2`, and `a, b < 2`. -/
def expand (k m a b : ℕ) (v : Planes) : Planes :=
  let x := v.slice 0 (size k)
  let y := v.slice (size k) (size (k + 1))
  let lo := part k a b
  let hi := part (k + 1) a b
  let r := lo 0 0 x
  let s := Planes.cat (size k) (lo 0 1 x) (lo 1 0 x)
  let t := Planes.cat (size (k + 1)) (hi 0 0 y) (lo 1 1 x)
  let u := Planes.cat (size (k + 1)) (hi 0 1 y) (hi 1 0 y)
  if m = 0 then Planes.cat (size k) r s
  else if m = 2 * k + 1 then Planes.cat (size k) r (Planes.cat (size (2 * k + 1)) s t)
  else Planes.cat (size k + size (2 * k + 1)) (Planes.cat (size k) r s)
    (Planes.cat (size (2 * k + 2)) t u)

private noncomputable def tests (k m : ℕ) : Block Poly :=
  if m = 0 then .empty
  else if m = 2 * k + 1 then group k 0 0
  else (group k 0 0).join (layer (2 * k + 1))

private theorem expand_fits {k m a b : ℕ} (ha : a < 2) (hb : b < 2)
    (hm : (m = 0 ∧ k = 0) ∨ m = 2 * k + 1 ∨ m = 2 * k + 2)
    {v : Planes} {g : Poly} (h : (layers k).Fits v g) :
    ((tests k m).join (layers m)).Fits (expand k m a b v) (lift a b g) := by
  have hx : (layer k).Fits (v.slice 0 (size k)) g := by
    intro j hj
    have ht := h j (Nat.lt_add_right _ hj)
    rw [Planes.get_slice _ _ (show j < size k from hj), Nat.zero_add]
    simpa [layers, Block.join, hj] using ht
  have hy : (layer (k + 1)).Fits (v.slice (size k) (size (k + 1))) g := by
    intro j hj
    have ht := h ((layer k).width + j) (Nat.add_lt_add_left hj _)
    rw [Planes.get_slice _ _ (show j < size (k + 1) from hj)]
    simpa [layers, Block.join, Nat.not_lt_of_ge (Nat.le_add_right _ _), layer] using ht
  have h0 : 0 < 2 := by decide
  have h1 : 1 < 2 := by decide
  have hr := part_fits ha hb h0 h0 hx
  have hs := (part_fits ha hb h0 h1 hx).cat (part_fits ha hb h1 h0 hx)
  have ht := (part_fits ha hb h0 h0 hy).cat (part_fits ha hb h1 h1 hx)
  have hu := (part_fits ha hb h0 h1 hy).cat (part_fits ha hb h1 h0 hy)
  rw [← odd] at hs hu
  rw [← even] at ht
  rcases hm with ⟨rfl, rfl⟩ | rfl | rfl
  · rw [← layer_zero] at hr
    intro j hj
    simpa [tests, Block.join, Block.empty] using
      (show (layers 0).Fits (expand 0 0 a b v) (lift a b g) from hr.cat hs) j hj
  · simp only [tests, expand, ite_eq_right (show 2 * k + 1 ≠ 0 by omega)]
    exact hr.cat (hs.cat ht)
  · rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by omega] at hu
    simp only [tests, expand, ite_eq_right (show 2 * k + 2 ≠ 0 by omega),
      ite_eq_right (show 2 * k + 2 ≠ 2 * k + 1 by omega)]
    exact (hr.cat hs).cat (ht.cat hu)

private theorem tests_vanish {k m : ℕ} (hm : (m = 0 ∧ k = 0) ∨ m = 2 * k + 1 ∨ m = 2 * k + 2)
    {g : Poly} (hp : ∀ i, VanishesTo (points i) m g) : (tests k m).Vanishes g := by
  have ht (h : 2 * k < m) : (group k 0 0).Vanishes g := by
    intro j _
    exact hp (pt j) _ _ (by have := powers_sum k j; omega)
  unfold tests
  split
  · intro j hj
    exact absurd hj (Nat.not_lt_zero _)
  split
  · exact ht (by omega)
  · apply (ht (by omega)).join
    intro j _
    exact hp (pt j) _ _ (by have := powers_sum (2 * k + 1) j; omega)

/-- A failed calculation or a list of surviving Taylor rows. -/
abbrev Table := Option (List Planes)

/-- Constant row for the two layers starting at degree zero. -/
def base : Table := some [⟨1023, 0, 0, 0⟩]

/-- Number of columns tested before the output layers. -/
def count (k m : ℕ) : ℕ :=
  if m = 0 then 0 else if m = 2 * k + 1 then size k else size k + size (2 * k + 1)

/-- Expand four lower tables for the factors `1, Y, X, XY`. Use the tests
below order `m` specified by `expand`. On success retain the two output layers
unless this is the terminal step. -/
def step (k m : ℕ) (terminal : Bool) (pivots guide : ℕ) (aa ab ba bb : Table) : Table := do
  let u ← aa
  let v ← ab
  let w ← ba
  let z ← bb
  eliminate (count k m) (if terminal then 0 else size m + size (m + 1)) pivots guide
    (u.map (expand k m 0 0) ++ v.map (expand k m 0 1) ++
      w.map (expand k m 1 0) ++ z.map (expand k m 1 1))

/-- For each polynomial of degree below `d` vanishing to order at least `m` at the ten
points, a successful table encodes some family spanning that polynomial. Read the two
layers starting at `m` for a nonterminal table and no columns for a terminal table. -/
def Covers (d m : ℕ) (terminal : Bool) (t : Table) : Prop :=
  ∀ xs, t = some xs → ∀ g : Poly, DegreeBelow d g → (∀ i, VanishesTo (points i) m g) →
    (if terminal then Block.empty else layers m).Spans xs g

/-- At order zero the empty nonterminal table covers strict degree bound zero,
by `DegreeBelow.zero`. -/
theorem covers_zero : Covers 0 0 false (some []) := by
  intro xs hx g hg _
  cases hx
  rw [hg.zero]
  exact ⟨0, by simp, Submodule.zero_mem _⟩

/-- At order zero the nonterminal constant row covers strict degree bound one,
using `MvPolynomial.totalDegree_eq_zero_iff_eq_C`. -/
theorem covers_base : Covers 1 0 false base := by
  intro xs hx g hg _
  cases hx
  have hf : (layers 0).Fits ⟨1023, 0, 0, 0⟩ 1 := by
    intro j hj
    have h1 (s i : ℕ) : (layer s).read i 1 = if s = 0 then 1 else 0 := by
      change (planeShift _ (1 : Poly)).coeff (planeExp (powers s i).1 (powers s i).2) = _
      rw [map_one, MvPolynomial.coeff_one]
      have he : 0 = planeExp (powers s i).1 (powers s i).2 ↔ s = 0 := by
        have := powers_sum s i
        constructor
        · intro h
          have hd := planeExp_degree (powers s i).1 (powers s i).2
          rw [← h] at hd
          simp at hd
          omega
        · intro h
          rw [show (powers s i).1 = 0 by omega, show (powers s i).2 = 0 by omega]
          simp [planeExp]
      simp only [he]
    change j < 10 + 20 at hj
    change ((if j < 10 then (layer 0).read j else (layer 1).read (j - 10)) (1 : Poly)) = _
    have ht : Nat.testBit 1023 j = decide (j < 10) := Nat.testBit_two_pow_sub_one 10 j
    split <;> rename_i hj' <;> simp [h1, Planes.get, ht, hj'] <;> rfl
  have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    (Nat.eq_zero_of_le_zero (degreeBelow_succ.mp hg))
  rw [he, ← mul_one (MvPolynomial.C _), ← MvPolynomial.smul_eq_C_mul]
  exact hf.singleton _

/-- Suppose the four nonterminal input tables cover strict degree bounds
`(d + 1) / 2`, `d / 2`, `d / 2`, and `(d - 1) / 2` at order `k` in natural arithmetic.
For `m = 2k + 1`, `m = 2k + 2`, or `k = m = 0`, any successful step, terminal or
nonterminal, covers strict degree bound `d` at order `m`. -/
theorem covers_step {d k m : ℕ} {aa ab ba bb : Table} {terminal : Bool} {pivots guide : ℕ}
    (hm : (m = 0 ∧ k = 0) ∨ m = 2 * k + 1 ∨ m = 2 * k + 2)
    (ha : Covers ((d + 1) / 2) k false aa) (hb : Covers (d / 2) k false ab)
    (hc : Covers (d / 2) k false ba) (hd : Covers ((d - 1) / 2) k false bb) :
    Covers d m terminal (step k m terminal pivots guide aa ab ba bb) := by
  intro xs hx g hg hp
  simp only [step, bind, Option.bind_eq_some_iff] at hx
  obtain ⟨as, ea, bs, eb, cs, ec, ds, ed, hrun⟩ := hx
  obtain ⟨u, v, w, z, eq, hu, hv, hw, hz, pu, pv, pw, pz⟩ :=
    split_jets hg hp (k := k) (by omega)
  have h0 : 0 < 2 := by decide
  have h1 : 1 < 2 := by decide
  have hex (a b : ℕ) (ha : a < 2) (hb : b < 2) {rows : List Planes} {f : Poly}
      (h : (layers k).Spans rows f) :
      ((tests k m).join (layers m)).Spans (rows.map (expand k m a b)) (lift a b f) :=
    h.map (lift a b) _ (fun _ _ h => expand_fits ha hb hm h)
  have hu' := hex _ _ h0 h0 (ha _ ea u hu pu)
  have hv' := hex _ _ h0 h1 (hb _ eb v hv pv)
  have hw' := hex _ _ h1 h0 (hc _ ec w hw pw)
  have hz' := hex _ _ h1 h1 (hd _ ed z hz pz)
  have ht := ((hu'.append hv').append hw').append hz'
  rw [← eq] at ht
  have hq : (tests k m).width = count k m := by
    unfold tests count
    split
    · rfl
    split <;> rfl
  cases terminal
  · refine eliminate_spans (k := pivots) (code := guide) ht (tests_vanish hm hp) ?_
    rw [hq]
    exact hrun
  · obtain ⟨f, hf, hf'⟩ := ht
    refine eliminate_spans (b := tests k m) (c := .empty) (k := pivots) (code := guide)
      ⟨f, ?_, hf'⟩ (tests_vanish hm hp) ?_
    · intro i hi j hj
      have hj' : j < (tests k m).width := hj
      have h := hf i hi j (Nat.lt_add_right _ hj')
      simpa [Block.join, hj'] using h
    · rw [hq]
      exact hrun

end MathlibExt.LinearAlgebra.PackedElimination.Jets
