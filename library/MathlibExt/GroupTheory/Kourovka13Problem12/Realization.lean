/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Rooted
public import MathlibExt.GroupTheory.Kourovka13Problem12.EdgeAction
import Mathlib.Tactic.Group

/-!
# Realising a diagram by isometries of a simplicial tree

For graphs of groups and their trees see J.-P. Serre, *Arbres, amalgames, SL₂*, Astérisque 46
(1977).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.Diagram

open Subgroup MulAction

universe u v

variable {G : Type u} [Group G] (T : Diagram G)

/- A simplicial tree in integer-distance coordinates, with representatives for each orbit
of vertices and oriented edges. There are no leaves, and at least one vertex has three
neighbours. -/
structure Realization (X : Type v) [MulAction G X] where
  d : X → X → ℕ
  zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  four : ∀ x y z w, d x z + d y w ≤ max (d x y + d z w) (d x w + d y z)
  step : ∀ x y z, d y z = 1 → d x y ≠ d x z
  parent : ∀ x y, x ≠ y → ∃ z, d y z = 1 ∧ d x z < d x y
  noLeaves : ∀ x a, ∃ y, d x y = 1 ∧ y ≠ a
  branch : ∃ x, ∀ a b, ∃ y, d x y = 1 ∧ y ≠ a ∧ y ≠ b
  inv : ∀ (g : G) x y, d (g • x) (g • y) = d x y
  q : T.I → X
  vertex : ∀ x, ∃ (i : T.I) (g : G), x = g • q i
  distinct : ∀ i j (g : G), g • q i = q j → i = j
  stab : ∀ i, stabilizer G (q i) = T.V i
  edge : ∀ e, d (q (T.o e)) (T.t e • q (T.o (T.rev e))) = 1
  cover : ∀ x y, d x y = 1 → ∃! e, ∃ g : G,
    x = g • q (T.o e) ∧ y = (g * T.t e) • q (T.o (T.rev e))

namespace Realization

variable {T} {X : Type v} [MulAction G X] (R : T.Realization X)

/- A vertex has at most one neighbour closer to a given vertex. -/
private theorem lower_unique (x y z w) (hyz : R.d y z = 1) (hyw : R.d y w = 1)
    (hz : R.d x z < R.d x y) (hw : R.d x w < R.d x y) : z = w := by
  have hf := R.four x z y w
  rw [R.symm z y] at hf
  exact (R.zero _ _).mp (by omega)

/- Two translates of a chosen vertex agree exactly when the elements differ by its vertex group. -/
theorem orbit_eq (i) (a b : G) : a • R.q i = b • R.q i ↔ a⁻¹ * b ∈ T.V i := by
  rw [← R.stab, mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]

/- Translates of the chosen oriented edges are edges. -/
theorem carries_edge (e) (g : G) :
    R.d (g • R.q (T.o e)) ((g * T.t e) • R.q (T.o (T.rev e))) = 1 := by
  rw [mul_smul, R.inv, R.edge]

/- Distance to the base vertex gives the rooted normal-form data. -/
def rooted : T.Rooted where
  level i g := R.d (R.q T.base) (g • R.q i)
  zero i g := by
    rw [R.zero]
    constructor
    · intro h
      have hi := R.distinct i _ g h.symm
      subst i
      exact ⟨rfl, by rwa [← R.stab, mem_stabilizer_iff, eq_comm]⟩
    · rintro ⟨rfl, hg⟩
      exact ((mem_stabilizer_iff.mp (show g ∈ stabilizer G (R.q T.base) by
        rwa [R.stab]))).symm
  same i g h := by
    have he : h.val • R.q i = R.q i := mem_stabilizer_iff.mp (by rw [R.stab]; exact h.property)
    rw [mul_smul, he]
  step e g := (R.step _ _ _ (R.carries_edge e g)).symm
  parent i g hg := by
    obtain ⟨y, hy, hl⟩ := R.parent _ _ (mt (R.zero _ _).mpr hg)
    obtain ⟨e, ⟨s, he, rfl⟩, _⟩ := R.cover _ _ hy
    have hi := R.distinct (T.o e) i (g⁻¹ * s) (by rw [mul_smul, ← he, inv_smul_smul])
    subst i
    exact ⟨e, s, rfl, (R.orbit_eq _ _ _).mp he.symm, hl⟩
  unique e f r s ho hsame hr hs := by
    have heq : r • R.q (T.o e) = s • R.q (T.o f) := by
      rw [← ho]; exact (R.orbit_eq _ _ _).mpr hsame
    have hh := R.carries_edge f s
    rw [← heq] at hh hs
    have he := R.lower_unique _ _ _ _ (R.carries_edge e r) hh hr hs
    have hu := (R.cover _ _ (R.carries_edge e r)).unique
      (show ∃ g : G, r • R.q (T.o e) = g • R.q (T.o e) ∧
        (r * T.t e) • R.q (T.o (T.rev e)) = (g * T.t e) • R.q (T.o (T.rev e)) from
        ⟨r, rfl, rfl⟩) (show ∃ g : G, r • R.q (T.o e) = g • R.q (T.o f) ∧
        (r * T.t e) • R.q (T.o (T.rev e)) = (g * T.t f) • R.q (T.o (T.rev f)) from
        ⟨s, heq, he⟩)
    subst f
    exact ⟨rfl, (R.orbit_eq _ _ _).mp he⟩

-- At a maximum of the displacement, every neighbour also maximizes it: a strict
-- decrease in one direction would force a strict increase in every other direction.
private theorem max_step (f : X → X) (hinj : Function.Injective f)
    (hadj : ∀ x y, R.d x y = 1 → R.d (f x) (f y) = 1) (x y : X) (hxy : R.d x y = 1)
    (hm : ∀ z, R.d z (f z) ≤ R.d x (f x)) : R.d x (f x) ≤ R.d y (f y) := by
  by_contra! h
  have hfy := hadj x y hxy
  have hl : R.d (f x) y < R.d (f x) x := by
    have ht := R.triangle y (f y) (f x)
    rw [R.symm y (f x), R.symm (f y) (f x)] at ht
    have hs := R.step (f x) x y hxy
    rw [R.symm (f x) x] at hs ⊢
    omega
  have hr : R.d x (f y) < R.d x (f x) := by
    have ht := R.triangle x y (f y)
    have hs := R.step x (f x) (f y) hfy
    omega
  obtain ⟨z, hz, hne⟩ := R.noLeaves x y
  have hfz := hadj x z hz
  have hu := (R.step (f x) x z hz).lt_or_gt.resolve_right
    (fun h' => hne (R.lower_unique _ _ _ _ hz hxy h' hl))
  have hv := (R.step x (f x) (f z) hfz).lt_or_gt.resolve_right
    (fun h' => hne (hinj (R.lower_unique _ _ _ _ hfz hfy h' hr)))
  have hf := R.four (f x) x z (f z)
  have hw := hm z
  rw [R.symm (f x) x] at hu hf
  omega

/- A bounded equivariant injection sending neighbours to neighbours is the identity. -/
theorem trivial_map (f : X → X) (hinj : Function.Injective f)
    (hact : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (hadj : ∀ x y, R.d x y = 1 → R.d (f x) (f y) = 1) : ∀ x, f x = x := by
  let disp (i) := R.d (R.q i) (f (R.q i))
  obtain ⟨i, -, hi⟩ := Set.Finite.exists_maximalFor disp Set.univ Set.finite_univ
    ⟨T.base, Set.mem_univ _⟩
  let p := R.q i
  have hp (y : X) : R.d y (f y) ≤ R.d p (f p) := by
    obtain ⟨j, g, rfl⟩ := R.vertex y
    rw [hact, R.inv]
    exact le_of_not_gt fun h => h.not_ge (hi (Set.mem_univ j) h.le)
  have every (x : X) : ∀ y, R.d y (f y) ≤ R.d x (f x) := by
    induction x using (measure (R.d p)).wf.induction with
    | h x ih =>
      by_cases he : p = x
      · rwa [← he]
      obtain ⟨z, hz, hl⟩ := R.parent p x he
      have hm := ih z hl
      rw [R.symm] at hz
      exact fun y => (hm y).trans (R.max_step f hinj hadj z x hz hm)
  obtain ⟨x, hbranch⟩ := R.branch
  have hmax := every x
  by_cases h : x = f x
  · intro y
    exact ((R.zero _ _).mp (Nat.eq_zero_of_le_zero ((hmax y).trans_eq ((R.zero _ _).mpr h)))).symm
  obtain ⟨a, ha, hax⟩ := R.parent _ _ (Ne.symm h)
  obtain ⟨b, hb, hbx⟩ := R.parent _ _ h
  obtain ⟨c, hc⟩ : ∃ c, ∀ y, f y = b → y = c := by
    by_cases he : ∃ y, f y = b
    · obtain ⟨c, hc⟩ := he
      exact ⟨c, fun y hy => hinj (hy.trans hc.symm)⟩
    exact ⟨x, fun y hy => (he ⟨y, hy⟩).elim⟩
  obtain ⟨y, hy, hya, hyc⟩ := hbranch a c
  have hfy := hadj x y hy
  have hl : R.d (f x) x < R.d (f x) y := (R.step _ _ _ hy).lt_or_gt.resolve_right
    (fun h' => hya (R.lower_unique _ _ _ _ hy ha h' hax))
  have hr : R.d x (f x) < R.d x (f y) := (R.step _ _ _ hfy).lt_or_gt.resolve_right
    (fun h' => hyc (hc y (R.lower_unique _ _ _ _ hfy hb h' hbx)))
  have hf := R.four (f x) x y (f y)
  have hp := mt (R.zero _ _).mp h
  have hu := hmax y
  rw [R.symm (f x) x] at hl hf
  omega

/- Translates of chosen vertices of different orbits are different. -/
private theorem same_idx {i j} {g h : G} (he : g • R.q i = h • R.q j) : i = j :=
  R.distinct _ _ (h⁻¹ * g) (by rw [mul_smul, he, inv_smul_smul])

/- Descent from coordinates to a map on the vertex set. -/
theorem descend (φ : MulAut G) (v : T.I → G)
    (hv : ∀ i g, (v i)⁻¹ * φ g * v i ∈ T.V i ↔ g ∈ T.V i) :
    ∃ f : X → X, Function.Injective f ∧ (∀ (g : G) x, f (g • x) = φ g • f x) ∧
      ∀ i (g : G), f (g • R.q i) = (φ g * v i) • R.q i := by
  have he (i) (g h : G) : (φ g * v i) • R.q i = (φ h * v i) • R.q i ↔
      g • R.q i = h • R.q i := by
    rw [R.orbit_eq, R.orbit_eq, ← hv i (g⁻¹ * h), map_mul, map_inv, mul_inv_rev]
    simp only [mul_assoc]
  choose idx t ht using R.vertex
  let f (x) := (φ (t x) * v (idx x)) • R.q (idx x)
  have hf (i) (g : G) : f (g • R.q i) = (φ g * v i) • R.q i := by
    have aux (x : X) (hx : g • R.q i = x) : f x = (φ g * v i) • R.q i := by
      have eq := hx.trans (ht x)
      unfold f
      have hi := R.same_idx eq
      rw [← hi] at eq ⊢
      exact (he _ _ _).mpr eq.symm
    exact aux _ rfl
  refine ⟨f, ?_, ?_, hf⟩
  · intro x y h
    obtain ⟨i, g, rfl⟩ := R.vertex x
    obtain ⟨j, k, rfl⟩ := R.vertex y
    rw [hf, hf] at h
    obtain rfl := R.same_idx h
    exact (he _ _ _).mp h
  intro g x
  obtain ⟨i, k, rfl⟩ := R.vertex x
  rw [← mul_smul, hf, hf, map_mul, mul_assoc, mul_smul]

include R in
/- A diagram with a realization is rigid. -/
theorem rigid : T.Rigid := by
  intro w hn he
  obtain ⟨f, hf, hm, hv⟩ := R.descend 1 (fun i => (w i)⁻¹) (by
    intro i g
    rw [inv_inv, MulAut.one_apply]
    exact hn i g)
  have hadj (x y) (hxy : R.d x y = 1) : R.d (f x) (f y) = 1 := by
    obtain ⟨d, ⟨g, rfl, rfl⟩, -⟩ := R.cover _ _ hxy
    obtain ⟨a, ha, b, hb, hab⟩ := he d
    have h₁ : (g * (w (T.o d))⁻¹) • R.q (T.o d) =
        (g * (w (T.o d))⁻¹ * a) • R.q (T.o d) := by
      rw [R.orbit_eq, inv_mul_cancel_left]; exact ha
    have h₂ : (g * T.t d * (w (T.o (T.rev d)))⁻¹) • R.q (T.o (T.rev d)) =
        (g * (w (T.o d))⁻¹ * a * T.t d) • R.q (T.o (T.rev d)) := by
      have h' : g * T.t d * (w (T.o (T.rev d)))⁻¹ = g * (w (T.o d))⁻¹ * a * T.t d * b := by
        rw [mul_assoc _ (T.t d) b, mul_assoc _ a, ← mul_assoc a, ← hab]; group
      rw [h', eq_comm, R.orbit_eq, inv_mul_cancel_left]
      exact hb
    rw [hv, hv, MulAut.one_apply, MulAut.one_apply, h₁, h₂, R.carries_edge]
  have hfix := R.trivial_map f hf hm hadj
  intro i
  have h := hv i 1
  rw [hfix, one_smul, MulAut.one_apply, one_mul] at h
  exact inv_mem_iff.mp (show (w i)⁻¹ ∈ T.V i by rw [← R.stab, mem_stabilizer_iff]; exact h.symm)

end Realization

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.Diagram
