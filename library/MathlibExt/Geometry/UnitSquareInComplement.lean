/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unit squares in the complement of unit-distance-free sets (Erdős Problem 214)

Source: T. F. Bloom, Erdős Problems, Problem #214, https://www.erdosproblems.com/214 (status PROVED
(LEAN)). UnsolvedMath record UM-30006769 (`EP-214`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A unit square is given by vertices `a, b, c, d` with `b - a ⊥ d - a`, `|ab| = |ad| = 1` and `c = b +
(d - a)`, in any position and orientation. Compared with the formal-conjectures statement
`ErdosProblems/214.lean` (a congruent copy of the unit square, equivalent; no code imported).

Call points of `S` red. If every unit square meets red, a unit chord of a red point's unit
circle forces exactly one red vertex on each opposite square edge, inward as well as outward.
The resulting alternating dodecagons propagate to two triangular lattices. Their periods
force a red translate by six in every unit direction, which gives two red points a unit apart.
-/

namespace MathlibExt.Geometry.UnitSquareInComplementErdosProblem214Wanted

/-- Erdős Problem 214: if no two points of `S ⊆ ℝ²` are at distance `1`, then the complement of `S`
contains the four vertices `a, b, b + (d - a), d` of a unit square. -/
@[expose] public def unitDistanceAvoidingComplementHasUnitSquare : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), (∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) →
    ∃ a b c d : EuclideanSpace ℝ (Fin 2), a ∉ S ∧ b ∉ S ∧ c ∉ S ∧ d ∉ S ∧
      inner ℝ (b - a) (d - a) = 0 ∧ dist a b = 1 ∧ dist a d = 1 ∧ c = b + (d - a)

-- Write a site as x + iy, with x and y in the triangular lattice ℤ[ω], ω² + ω + 1 = 0.
private abbrev Tri := ℤ × ℤ
private abbrev Site := Tri × Tri

private def turn (x : Tri) : Tri := (-x.2, x.1 - x.2)
private def quarter (v : Site) : Site := (-v.2, v.1)
private def dir : Fin 6 → Tri := ![(1, 0), (0, -1), (-1, -1), (-1, 0), (0, 1), (1, 1)]
private abbrev UnitStep (v : Site) := ∃ j : Fin 6, v = (dir j, 0) ∨ v = (0, dir j)
private def side (v : Site) (negate : Bool) := if negate then -quarter v else quarter v

private structure Rules (P : Site → Prop) : Prop where
  apart : ∀ p v, UnitStep v → P p → ¬ P (p + v)
  hit : ∀ p v s, UnitStep v →
    P p ∨ P (p + v) ∨ P (p + side v s) ∨ P (p + v + side v s)

-- If the near edge is on the unit circle, the opposite edge has exactly one red endpoint.
private abbrev Linked (a b : Site) := UnitStep (b - a) ∧ ∃ s : Bool,
  UnitStep (a + side (b - a) s) ∧ UnitStep (b + side (b - a) s)

private theorem flip {P} (h : Rules P) {p a b} (hp : P p) (hab : Linked a b) :
    P (p + a) ↔ ¬ P (p + b) := by
  obtain ⟨he, s, ha, hb⟩ := hab
  have hn := h.apart (p + a) _ he
  have hh := h.hit (p + a) _ s he
  rw [add_add_sub_cancel] at hn hh
  rw [add_assoc p a, add_assoc p b] at hh
  simp only [h.apart _ _ ha hp, h.apart _ _ hb hp, or_false] at hh
  exact ⟨hn, hh.resolve_right⟩

-- The two alternating hexagons on each shell are the images of the six lattice units.
private def arm (outer parity : Bool) (x : Tri) : Site :=
  (x, if outer then (if parity then -turn x else turn (turn x))
    else (if parity then turn x else -turn (turn x)))

private theorem links : ∀ (s : Bool) (i : Fin 6),
    Linked (arm s false (dir i)) (arm s true (dir i)) ∧
    Linked (arm s false (dir i)) (arm s true (dir (i + 1))) := by
  intro s i
  constructor
  · refine ⟨⟨i + (if s then 0 else 3), Or.inr ?_⟩, !s,
      ⟨i + (if s then 2 else 5), Or.inr ?_⟩, ⟨i + (if s then 1 else 4), Or.inr ?_⟩⟩
    all_goals cases s <;> fin_cases i <;> decide
  · refine ⟨⟨i + 2, Or.inl ?_⟩, s, ⟨i, Or.inl ?_⟩, ⟨i + 1, Or.inl ?_⟩⟩
    all_goals cases s <;> fin_cases i <;> decide

private abbrev Phase (P : Site → Prop) (p : Site) (s b : Bool) :=
  P p ∧ P (p + arm s b (dir 0))

private theorem phases {P} (h : Rules P) {p} (hp : P p) (s : Bool) :
    (∃ b, Phase P p s b) ∧ (Phase P p s false → ¬ Phase P p s true) ∧
    ∀ b i, P (p + arm s b (dir i)) ↔ P (p + arm s b (dir 0)) := by
  have paired (i) := flip h hp (links s i).1
  refine ⟨?_, fun hf ht => (paired 0).mp hf.2 ht.2, ?_⟩
  · rcases or_iff_not_imp_right.mpr (paired 0).mpr with hf | ht
    · exact ⟨false, hp, hf⟩
    · exact ⟨true, hp, ht⟩
  · intro b i
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have next := flip h hp (links s j.castSucc).2
      rw [show j.castSucc + 1 = j.succ from Fin.ext (Nat.mod_eq_of_lt j.succ.isLt)] at next
      cases b
      · exact ((paired j.succ).trans next.symm).trans ih
      · exact (not_iff_not.mp (next.symm.trans (paired j.castSucc))).trans ih

private theorem arm_add (s b : Bool) (x y : Tri) : arm s b (x + y) = arm s b x + arm s b y := by
  cases s <;> cases b <;> ext <;> simp [arm, turn] <;> omega

-- A red neighbor sees the starting point as its opposite neighbor, so keeps the same phase.
private theorem travel {P} (h : Rules P) {p s b} (hp : Phase P p s b) (x : Tri) :
    Phase P (p + arm s b x) s b := by
  let F (t : Tri) := Phase P (p + arm s b t) s b
  have step (t : Tri) (ht : F t) (j : Fin 6) : F (t + dir j) := by
    let z := p + arm s b t
    have hz : P (z + arm s b (dir j)) := ((phases h ht.1 s).2.2 b j).mpr ht.2
    have opp : ∀ (s b : Bool) (j : Fin 6), arm s b (dir (j + 3)) = -arm s b (dir j) := by decide
    change Phase P (p + arm s b (t + dir j)) s b
    rw [arm_add, ← add_assoc]
    refine ⟨hz, ((phases h hz s).2.2 b (j + 3)).mp ?_⟩
    simpa only [opp, add_neg_cancel_right] using ht.1
  have hzero : F (0, 0) := by
    have hz : arm s b (0, 0) = 0 := by cases s <;> cases b <;> decide
    simpa only [F, hz, add_zero] using hp
  obtain ⟨m, n⟩ := x
  change F (m, n)
  induction n with
  | succ k ih => simpa [dir] using step _ ih 4
  | pred k ih => simpa [dir, sub_eq_add_neg] using step _ ih 1
  | zero =>
    induction m with
    | zero => exact hzero
    | succ k ih => exact step _ ih 0
    | pred k ih => simpa [dir, sub_eq_add_neg] using step _ ih 3

-- The two inner slopes differ by one, so their lattice cosets through any two sites intersect.
private theorem cross (b : Bool) (q : Site) : ∃ x y : Tri,
    arm false b x = q + arm false (!b) y := by
  let t := q.2 - (arm false (!b) q.1).2
  let x := if b then -t else t
  refine ⟨x, x - q.1, ?_⟩
  cases b <;> ext <;> simp [x, t, arm, turn] <;> omega

private theorem six_red {P} (h : Rules P) (h0 : P 0) : P ((6, 0), 0) := by
  obtain ⟨a, ha⟩ := (phases h h0 true).1
  obtain ⟨b, hb⟩ := (phases h h0 false).1
  -- Each pair of inner and outer lattices generates the horizontal period six.
  have hex : ∃ x y, arm true a x + arm false b y = ((6, 0), 0) := by
    cases a <;> cases b
    · exact ⟨(3, 0), (3, 0), by decide⟩
    · exact ⟨(4, 2), (2, -2), by decide⟩
    · exact ⟨(2, -2), (4, 2), by decide⟩
    · exact ⟨(3, 0), (3, 0), by decide⟩
  obtain ⟨x, y, hxy⟩ := hex
  let q := arm true a x
  have hq : P q := by simpa [q] using (travel h ha x).1
  obtain ⟨c, hc⟩ := (phases h hq false).1
  obtain rfl | hne := eq_or_ne c b
  · rw [← hxy]
    exact (travel h hc y).1
  rw [Bool.eq_not_of_ne hne] at hc
  obtain ⟨u, v, huv⟩ := cross b q
  have h₁ := travel h hb u
  rw [zero_add, huv] at h₁
  have h₂ := travel h hc v
  have hn := (phases h h₁.1 false).2.1
  cases b
  · exact (hn h₁ h₂).elim
  · exact (hn h₂ h₁).elim

open Complex

private noncomputable def coeff (x : Tri) : ℂ := x.1 + x.2 * (⟨-1/2, Real.sqrt 3/2⟩ : ℂ)
private noncomputable def coord (v : Site) : ℂ := coeff v.1 + I * coeff v.2

private theorem coord_add (x y : Site) : coord (x + y) = coord x + coord y := by
  simp only [coord, coeff, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

private theorem coord_side (v : Site) (s : Bool) :
    coord (side v s) = (if s then -I else I) * coord v := by
  cases s <;> simp [side, quarter, coord, coeff, mul_add, ← mul_assoc] <;> ring

private theorem unit_coord {v : Site} (hv : UnitStep v) : ‖coord v‖ = 1 := by
  have hd (j : Fin 6) : ‖coeff (dir j)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    fin_cases j <;>
      norm_num [dir, coeff, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hz : coeff 0 = 0 := by simp [coeff]
  obtain ⟨j, rfl | rfl⟩ := hv <;> simp [coord, hz, hd]

private abbrev Avoids (R : ℂ → Prop) := ∀ z u, ‖u‖ = 1 → R z → ¬ R (z + u)
private abbrev Hits (R : ℂ → Prop) := ∀ z u (s : Bool), ‖u‖ = 1 →
  let v := (if s then -I else I) * u
  R z ∨ R (z + u) ∨ R (z + v) ∨ R (z + u + v)

private theorem six_translate {R} (he : Avoids R) (hs : Hits R) (z u : ℂ) (hz : R z)
    (hu : ‖u‖ = 1) : R (z + 6 * u) := by
  let P v := R (z + u * coord v)
  have rules : Rules P := by
    constructor
    · intro p v hv hp
      simpa [P, coord_add, mul_add, ← add_assoc] using
        he (z + u * coord p) (u * coord v) (by rw [norm_mul, hu, unit_coord hv, one_mul]) hp
    · intro p v s hv
      have hh := hs (z + u * coord p) (u * coord v) s (by rw [norm_mul, hu, unit_coord hv, one_mul])
      simpa [P, coord_add, coord_side, mul_add, add_assoc, mul_left_comm] using hh
  simpa [P, coord, coeff, mul_comm u] using six_red rules (by simpa [P, coord, coeff] using hz)

private theorem impossible {R} (he : Avoids R) (hs : Hits R) : False := by
  obtain ⟨z, hz⟩ : ∃ z, R z := by
    rcases hs 0 1 false (by simp) with h | h | h | h <;> exact ⟨_, h⟩
  let u : ℂ := ⟨-1/12, Real.sqrt 143/12⟩
  let v : ℂ := ⟨1/12, Real.sqrt 143/12⟩
  have norms : ‖u‖ = 1 ∧ ‖v‖ = 1 := by
    constructor <;> apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <;>
      rw [Complex.sq_norm, Complex.normSq_apply] <;> dsimp [u, v] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 143)]
  apply he _ 1 (by simp) (six_translate he hs z u hz norms.1)
  convert six_translate he hs z v hz norms.2 using 1
  apply Complex.ext <;> norm_num [u, v, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im]
  ring

/--
Resolved true: Juhász proved that the complement of a set with no two points at distance `1`
contains a congruent copy of every four-point configuration, in particular of the unit square;
erdosproblems.com/214 lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem
#214, https://www.erdosproblems.com/214 (status PROVED (LEAN)); resolution: R. Juhász, Ramsey type
theorems in the plane, J. Combin. Theory Ser. A 27 (1979), 152-160, erdosproblems.com/214: proved by
Juhász, who showed that the complement contains a congruent copy of every four-point set,
https://doi.org/10.1016/0097-3165(79)90042-6.
-/
public theorem unitDistanceAvoidingComplementHasUnitSquare_holds :
    unitDistanceAvoidingComplementHasUnitSquare := by
  intro S hS
  classical
  let e := Complex.orthonormalBasisOneI.repr
  let R (z : ℂ) := e z ∈ S
  have he : Avoids R := by
    intro z u hu hz hzu
    apply hS _ hz _ hzu
    rw [e.dist_map, dist_eq_norm']
    simpa using hu
  by_contra hn
  apply impossible he
  intro z u s hu
  let v := (if s then -I else I) * u
  have hv : ‖v‖ = 1 := by cases s <;> simp [v, hu]
  have huv : inner ℝ u v = 0 := by
    cases s <;> simp [v, Complex.inner, Complex.mul_re, Complex.mul_im] <;> ring
  change R z ∨ R (z + u) ∨ R (z + v) ∨ R (z + u + v)
  by_contra! hall
  obtain ⟨ha, hb, hd, hc⟩ := hall
  apply hn
  refine ⟨e z, e (z + u), e (z + u + v), e (z + v), ha, hb, hc, hd, ?_, ?_, ?_, ?_⟩
  · simpa [map_add, e.inner_map_map] using huv
  · simpa [e.dist_map, dist_eq_norm'] using hu
  · simpa [e.dist_map, dist_eq_norm'] using hv
  · simp [map_add]

end MathlibExt.Geometry.UnitSquareInComplementErdosProblem214Wanted
