/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree.Spider
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chapter 6. The map is polynomial-time

The instance `(graphThick n es).inst (graphK n es)` is computed from the lists of blanks that
`KemenyScore.parseGraph` produces, as in the 2-subdivision module: vertex counts are lengths,
the wall offsets have closed forms, the three edge lists are `flatMap`s over ranges of
polynomially bounded length, and every coordinate is arithmetic in `n` and `es` (`poly_thickOf`).
-/

@[expose] public section

open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementTwoSubdivisionPlanar
  (Nc Rc ac bc cl wt dv eu ev nS eW base kk supp xc sc dc CountedGraph kk_le_three base_le_any
    wt_le_any)

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree
namespace Internal

/-! ### Closed forms -/

section Closed

-- The vertex `(u, c, r, b)` of a thickened spider whose center has `l0` columns and whose chain
-- walls have `l1` columns.
private def vxP (w l0 l1 u c r b : ℕ) : ℕ :=
  2 * w * (if u = 0 then 0 else l0 + (u - 1) * l1) + 2 * (w * c + r) + b

private def ringP (m w l0 l1 : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun u => (List.range (if u = 0 then l0 else l1)).flatMap fun c =>
    (List.range w).flatMap fun r =>
      [(vxP w l0 l1 u c r 0, vxP w l0 l1 u c r 1),
        (vxP w l0 l1 u c r 1, vxP w l0 l1 u ((c + 1) % (if u = 0 then l0 else l1)) r 0)]

private def radialP (m w l0 l1 : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun u => (List.range (if u = 0 then l0 else l1)).flatMap fun c =>
    (List.range (w - 1)).map fun r => (vxP w l0 l1 u c r 1, vxP w l0 l1 u c (r + 1) 0)

-- The lanes: `M` weighted edges, chains of `c` edges, and `weight i` for the edge of index `i`,
-- which joins the walls `i` (or the center) and `i + 1`.
private def laneP (M c w s q l0 l1 : ℕ) (weight : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range M).flatMap fun i => (List.range (3 * weight i)).map fun k =>
    (vxP w l0 l1 (if i % c = 0 then 0 else i)
        (if i % c = 0 then ((i / c) * (q + 2) + k + 1) * s else (k + 1) * s) (w - 1) 1,
      vxP w l0 l1 (i + 1) (2 * ((q + 1) * s) + 1 - (k + 1) * s) (w - 1) 1)

variable {N R : ℕ} {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ} {W S Q : ℕ}

private theorem off_spider (u : ℕ) : (spiderThick N R a b W S Q).off u =
    2 * W * (if u = 0 then 0 else (N * (Q + 2) * S + 2) + (u - 1) * (2 * ((Q + 1) * S) + 2)) := by
  unfold Thick.off spiderThick centerTop chainTop
  dsimp only
  rcases u with _ | u
  · simp
  · rw [Finset.sum_range_succ']
    simp [Finset.sum_const, Nat.add_comm]

private theorem vx_spider (u c r h : ℕ) : (spiderThick N R a b W S Q).vx u c r h =
    vxP W (N * (Q + 2) * S + 2) (2 * ((Q + 1) * S) + 2) u c r h := by
  unfold Thick.vx vxP
  rw [off_spider]
  rfl

private theorem zipIdx_range (n : ℕ) :
    (List.range n).zipIdx = (List.range n).map fun i => (i, i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

private theorem lanes_spider : (spiderThick N R a b W S Q).laneEdges =
    laneP (N * cl R) (cl R) W S Q (N * (Q + 2) * S + 2) (2 * ((Q + 1) * S) + 2)
      fun i => wt a b (i / cl R) (i % cl R) := by
  unfold Thick.laneEdges laneP
  change (spiderE N R a b).zipIdx.flatMap _ = _
  rcases Nat.eq_zero_or_pos (cl R) with h0 | hc
  · have : spiderE N R a b = [] := by unfold spiderE; simp [h0]
    rw [this, h0]
    simp
  rw [spiderE_eq hc, List.zipIdx_map, zipIdx_range, List.map_map, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  have hdm := Nat.div_add_mod i (cl R)
  rw [Nat.mul_comm] at hdm
  have h1 : eu R (i / cl R) (i % cl R) = if i % cl R = 0 then 0 else i := by
    unfold eu dv
    split_ifs with h
    · rfl
    · omega
  have h2 : ev R (i / cl R) (i % cl R) = i + 1 := by
    unfold ev dv; omega
  simp only [Function.comp_apply, Prod.map_apply, id_eq, h1, h2, vx_spider]
  unfold spiderThick chainTop
  rfl

private theorem inst_spider (K : ℕ) : (spiderThick N R a b W S Q).inst K =
    (2 * W * ((N * (Q + 2) * S + 2) + N * cl R * (2 * ((Q + 1) * S) + 2)),
      ringP (1 + N * cl R) W (N * (Q + 2) * S + 2) (2 * ((Q + 1) * S) + 2) ++
        radialP (1 + N * cl R) W (N * (Q + 2) * S + 2) (2 * ((Q + 1) * S) + 2) ++
        laneP (N * cl R) (cl R) W S Q (N * (Q + 2) * S + 2) (2 * ((Q + 1) * S) + 2)
          fun i => wt a b (i / cl R) (i % cl R), 2 * W + 1 + 3 * K) := by
  have hsize : (spiderThick N R a b W S Q).size =
      2 * W * ((N * (Q + 2) * S + 2) + N * cl R * (2 * ((Q + 1) * S) + 2)) := by
    unfold Thick.size
    change (spiderThick N R a b W S Q).off (nS N R) = _
    rw [off_spider]
    unfold nS
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have hring : (spiderThick N R a b W S Q).ringEdges =
      ringP (1 + N * cl R) W (N * (Q + 2) * S + 2) (2 * ((Q + 1) * S) + 2) := by
    unfold Thick.ringEdges ringP
    simp only [vx_spider]
    rfl
  have hradial : (spiderThick N R a b W S Q).radialEdges =
      radialP (1 + N * cl R) W (N * (Q + 2) * S + 2) (2 * ((Q + 1) * S) + 2) := by
    unfold Thick.radialEdges radialP
    simp only [vx_spider]
    rfl
  unfold Thick.inst Thick.edges
  rw [hsize, hring, hradial, lanes_spider]
  rfl

end Closed

/-! ### Polynomial time -/

section Poly

@[fun_prop]
private theorem polyRaw_natMod {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw fun x => f x % g x :=
  PolyRaw.comp (PolyRaw.pair hf hg) BinaryNatArith.natMod_raw

@[fun_prop]
private theorem polyRaw_count {α : Type} [BitstringEncoding α] {l : α → List ℕ} {x : α → ℕ}
    (hl : PolyRaw l) (hx : PolyRaw x) : PolyRaw fun y => (l y).count (x y) := by
  have h : PolyRaw fun y => ((l y).filter fun c => decide (c = x y)).length := by fun_prop
  refine h.congr fun y => ?_
  rw [List.count_eq_length_filter]
  congr 1

@[fun_prop]
private theorem polyRaw_range_ite {α : Type} [BitstringEncoding α] {p : α → Prop}
    [DecidablePred p] {l l' : α → List ℕ} (hp : PolyRaw fun x => decide (p x)) (hl : PolyRaw l)
    (hl' : PolyRaw l') :
    PolyRaw fun x => List.range (if p x then (l x).length else (l' x).length) := by
  have h : PolyRaw fun x => List.range (if p x then l x else l' x).length := by fun_prop
  refine h.congr fun x => ?_
  split_ifs <;> rfl

private theorem poly_ringP : PolyRaw fun q : (List ℕ × List ℕ) × List ℕ × List ℕ =>
    ringP q.1.1.length q.1.2.length q.2.1.length q.2.2.length := by
  unfold ringP vxP
  fun_prop

private theorem poly_radialP : PolyRaw fun q : (List ℕ × List ℕ) × List ℕ × List ℕ =>
    radialP q.1.1.length (q.1.2.length + 1) q.2.1.length q.2.2.length := by
  unfold radialP vxP
  simp only [Nat.add_sub_cancel]
  fun_prop

-- The numbers of the thickened spider of a graph.
private def nG (g : CountedGraph) : ℕ := Nc g.1.length g.2
private def cG (g : CountedGraph) : ℕ := cl (Rc g.1.length g.2)
private def kG (g : CountedGraph) : ℕ := bc g.1.length g.2 0
private def aG (g : CountedGraph) : ℕ := ac g.1.length g.2 0 0
private def wG (g : CountedGraph) (i : ℕ) : ℕ :=
  wt (ac g.1.length g.2) (bc g.1.length g.2) (i / cG g) (i % cG g)

section Numbers

variable {α : Type} [BitstringEncoding α] {f : α → CountedGraph} {i : α → ℕ}

@[fun_prop]
private theorem poly_nG (hf : PolyRaw f) : PolyRaw fun x => nG (f x) := by
  unfold nG Nc; fun_prop

@[fun_prop]
private theorem poly_cG (hf : PolyRaw f) : PolyRaw fun x => cG (f x) := by
  unfold cG cl Rc; fun_prop

@[fun_prop]
private theorem poly_kG (hf : PolyRaw f) : PolyRaw fun x => kG (f x) := by
  unfold kG bc kk supp xc sc dc Rc Nc; fun_prop

@[fun_prop]
private theorem poly_aG (hf : PolyRaw f) : PolyRaw fun x => aG (f x) := by
  unfold aG ac base kk supp xc sc dc Rc; fun_prop

@[fun_prop]
private theorem poly_wG (hf : PolyRaw f) (hi : PolyRaw i) : PolyRaw fun x => wG (f x) (i x) := by
  unfold wG wt eW ac bc base kk supp xc sc dc Rc Nc; fun_prop

end Numbers

private theorem enc_len (g : CountedGraph) :
    g.1.length + g.2.length ≤ (bitEncode g).length := by
  rw [PolyRaw.length_encode_prod]
  have h1 := PolyRaw.length_le_encode_list g.1
  have h2 := PolyRaw.length_le_encode_list g.2
  omega

private theorem nG_le (g : CountedGraph) : nG g ≤ 4 + 4 * (bitEncode g).length := by
  have := enc_len g; unfold nG Nc; omega

private theorem cG_le (g : CountedGraph) : cG g ≤ 8 * (bitEncode g).length := by
  have := enc_len g; unfold cG cl Rc; omega

private theorem square_le (g : CountedGraph) : 500 * (g.1.length + g.2.length + 1) ^ 2 ≤
    500 * ((bitEncode g).length + 1) ^ 2 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := enc_len g; omega) _)

private theorem kG_add_aG_le (g : CountedGraph) :
    kG g + aG g ≤ 500 * ((bitEncode g).length + 1) ^ 2 := by
  refine le_trans ?_ (square_le g)
  have hR : Rc g.1.length g.2 ≤ 4 * (g.1.length + g.2.length) := by unfold Rc; omega
  have hN : Nc g.1.length g.2 / 2 = 2 + 2 * (g.1.length + g.2.length) := by unfold Nc; omega
  have hk := kk_le_three g.1.length g.2 0
  have hb := base_le_any g.1.length g.2 0 0
  unfold kG aG bc ac
  rw [hN]
  generalize g.1.length + g.2.length = t at *
  have h1 : (2 + 2 * t) * (Rc g.1.length g.2 - 0) * 22 ≤ (2 + 2 * t) * (4 * t) * 22 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have h2 : (Rc g.1.length g.2 - 0) * 22 ≤ 4 * t * 22 := Nat.mul_le_mul_right _ (by omega)
  nlinarith

private theorem wG_le (g : CountedGraph) (i : ℕ) :
    wG g i ≤ 500 * ((bitEncode g).length + 1) ^ 2 :=
  le_trans (wt_le_any _ _ _ _) (square_le g)

-- The lanes, with the numbers of the walls in binary beside the graph.
private theorem poly_laneP : PolyRaw fun h : CountedGraph × ℕ × ℕ × ℕ × ℕ × ℕ =>
    laneP (nG h.1 * cG h.1) (cG h.1) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
      (wG h.1) := by
  unfold laneP
  refine PolyRaw.listFlatMap (PolyRaw.range
    (g := fun h : CountedGraph × ℕ × ℕ × ℕ × ℕ × ℕ => nG h.1 * cG h.1) (by fun_prop)
    ((Polynomial.C 4 + Polynomial.C 4 * Polynomial.X) * (Polynomial.C 8 * Polynomial.X))
    (fun h => ?_)) ?_
  · have := PolyRaw.length_encode_fst_le h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact Nat.mul_le_mul (le_trans (nG_le h.1) (by omega)) (le_trans (cG_le h.1) (by omega))
  refine PolyRaw.listMap (PolyRaw.range
    (g := fun p : (CountedGraph × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => 3 * wG p.1.1 p.2) (by fun_prop)
    (Polynomial.C 3 * (Polynomial.C 500 * (Polynomial.X + 1) ^ 2)) (fun p => ?_)) ?_
  · have h1 := PolyRaw.length_encode_fst_le p
    have h2 := PolyRaw.length_encode_fst_le p.1
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.mul_le_mul_left _ (le_trans (wG_le _ _)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  · unfold vxP
    fun_prop

-- Rings, port spacing, lane slots, and columns of the two kinds of walls.
private def w1 (g : CountedGraph) : ℕ := 3 * kG g + 1
private def s1 (g : CountedGraph) : ℕ := 9 * kG g + 6
private def q1 (g : CountedGraph) : ℕ := 3 * (kG g + aG g)
private def l0 (g : CountedGraph) : ℕ := nG g * (q1 g + 2) * s1 g + 2
private def l1 (g : CountedGraph) : ℕ := 2 * ((q1 g + 1) * s1 g) + 2

private theorem poly_m : PolyRaw fun g : CountedGraph => List.range (1 + nG g * cG g) := by
  refine PolyRaw.range (by fun_prop) (Polynomial.C 1 +
    (Polynomial.C 4 + Polynomial.C 4 * Polynomial.X) * (Polynomial.C 8 * Polynomial.X))
    fun g => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  exact Nat.add_le_add_left (Nat.mul_le_mul (nG_le g) (cG_le g)) _

private theorem poly_w (d : ℕ) : PolyRaw fun g : CountedGraph => List.range (3 * kG g + d) := by
  refine PolyRaw.range (by fun_prop)
    (Polynomial.C 3 * (Polynomial.C 500 * (Polynomial.X + 1) ^ 2) + Polynomial.C d) fun g => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  have := kG_add_aG_le g
  omega

private theorem poly_l0 : PolyRaw fun g : CountedGraph => List.range (l0 g) := by
  refine PolyRaw.range (by unfold l0 q1 s1; fun_prop)
    ((Polynomial.C 4 + Polynomial.C 4 * Polynomial.X) *
      (Polynomial.C 3 * (Polynomial.C 500 * (Polynomial.X + 1) ^ 2) + Polynomial.C 2) *
      (Polynomial.C 9 * (Polynomial.C 500 * (Polynomial.X + 1) ^ 2) + Polynomial.C 6) +
      Polynomial.C 2) fun g => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  have := kG_add_aG_le g
  unfold l0 q1 s1
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul (nG_le g) (by omega)) (by omega)) _

private theorem poly_l1 : PolyRaw fun g : CountedGraph => List.range (l1 g) := by
  refine PolyRaw.range (by unfold l1 q1 s1; fun_prop)
    (Polynomial.C 2 *
      ((Polynomial.C 3 * (Polynomial.C 500 * (Polynomial.X + 1) ^ 2) + Polynomial.C 1) *
      (Polynomial.C 9 * (Polynomial.C 500 * (Polynomial.X + 1) ^ 2) + Polynomial.C 6)) +
      Polynomial.C 2) fun g => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  have := kG_add_aG_le g
  unfold l1 q1 s1
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))) _

end Poly

-- The thickened instance of a graph.
@[nolint docBlame] def thickOf (n : ℕ) (es : List (ℕ × ℕ)) :
    MinimumCutLinearArrangement.MinimumCutLinearArrangementInstance :=
  (graphThick n es).inst (graphK n es)

-- The thickened instance is computed in polynomial time from the lists of blanks.
theorem poly_thickOf :
    PolyRaw fun x : List (List Bool) × List (List (List Bool) × List (List Bool)) =>
      thickOf x.1.length (x.2.map fun p => (p.1.length, p.2.length)) := by
  have lengths : PolyRaw
      fun x : List (List Bool) × List (List (List Bool) × List (List Bool)) =>
        (x.1, x.2.map fun p => (p.1.length, p.2.length)) := by
    fun_prop
  refine lengths.comp (g := fun g : CountedGraph => thickOf g.1.length g.2) ?_
  have ring := PolyRaw.comp (PolyRaw.pair (PolyRaw.pair poly_m (poly_w 1))
    (PolyRaw.pair poly_l0 poly_l1)) poly_ringP
  have radial := PolyRaw.comp (PolyRaw.pair (PolyRaw.pair poly_m (poly_w 0))
    (PolyRaw.pair poly_l0 poly_l1)) poly_radialP
  have lanes := PolyRaw.comp (f := fun g : CountedGraph => (g, w1 g, s1 g, q1 g, l0 g, l1 g))
    (by unfold l0 l1 w1 s1 q1; fun_prop) poly_laneP
  simp only [List.length_range, Nat.add_zero] at ring radial
  have size : PolyRaw fun g : CountedGraph =>
      2 * w1 g * (l0 g + nG g * cG g * l1 g) := by
    unfold l0 l1 w1 s1 q1; fun_prop
  have bound : PolyRaw fun g : CountedGraph => 2 * w1 g + 1 + 3 * kG g := by
    unfold w1; fun_prop
  exact (size.pair (((ring.append radial).append lanes).pair bound)).congr fun g =>
    (inst_spider _).symm

end Internal
end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree
