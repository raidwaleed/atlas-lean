/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Polytope.ProjectiveUniqueness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rigidity via pairs of lifted points

For core vectors `a x` and pairs `q j false`, `q j true`, put each pair at height one
in its own new coordinate. This makes a linear relation visible to the face structure:
any row nonnegative on the core extends to a nonnegative row by subtracting its minimum
on each pair in the corresponding height coordinate. A tie on a pair becomes two zeros.
We give sufficient conditions for these data to force projective uniqueness.
-/

namespace MathlibExt.Geometry.Polytope.ProjectiveRigidity

open Module MathlibExt.Geometry.ProjectivelyUniquePolytopesOWR11136Problem019Wanted

variable {A I J : Type} [Fintype I]

/-- The second value vanishes when the first vanishes and is positive when the first is
positive. No condition is imposed when the first is negative. -/
@[expose] public def Tracks (x y : ℝ) : Prop := (x = 0 → y = 0) ∧ (0 < x → 0 < y)

/-- A change of the core vectors `a` and auxiliary pairs `q` preserving zeros and positive
coordinates. Every row nonnegative on `a` must have a corresponding row preserving zeros
and positive values on the core and on coordinate vectors, and all ties within pairs. -/
@[expose] public def PreservesRows (a a' : A → I → ℝ) (q q' : J → Bool → I → ℝ) : Prop :=
  (∀ x i, Tracks (a x i) (a' x i)) ∧ (∀ j b i, Tracks (q j b i) (q' j b i)) ∧
    ∀ p : I → ℝ, (∀ x, 0 ≤ p ⬝ᵥ a x) → ∃ r : I → ℝ,
      (∀ i, Tracks (p i) (r i)) ∧ (∀ x, Tracks (p ⬝ᵥ a x) (r ⬝ᵥ a' x)) ∧
      ∀ j, p ⬝ᵥ q j true = p ⬝ᵥ q j false → r ⬝ᵥ q' j true = r ⬝ᵥ q' j false

private lemma Tracks.scale {x y t : ℝ} (h : Tracks x y) (ht : 0 < t) : Tracks x (t * y) :=
  ⟨fun hx => by rw [h.1 hx, mul_zero], fun hx => mul_pos ht (h.2 hx)⟩

private abbrev Ambient (I J : Type) := I ⊕ J → ℝ
private abbrev Label (A J : Type) := A ⊕ J × Bool

private noncomputable def lifted [DecidableEq J] (a : A → I → ℝ) (q : J → Bool → I → ℝ) :
    Label A J → Ambient I J
  | .inl x => Sum.elim (a x) 0
  | .inr (j, b) => Sum.elim (q j b) (Pi.single j 1)

variable [Fintype J]

/-- A row `w` acts on a vector `x` at height zero through its `I` coordinates alone. -/
private lemma row_core (w : Ambient I J) (x : I → ℝ) :
    w ⬝ᵥ Sum.elim x 0 = (w ∘ .inl) ⬝ᵥ x := by simp [dotProduct]

/-- On a vector `x` whose only nonzero height is one, in coordinate `j`, a row `w` adds its
entry at `j` to its value on `x`. -/
private lemma row_pair [DecidableEq J] (w : Ambient I J) (x : I → ℝ) (j : J) :
    w ⬝ᵥ Sum.elim x (Pi.single j 1) = (w ∘ .inl) ⬝ᵥ x + w (.inr j) := by
  simp [dotProduct, Pi.single_apply]

variable [DecidableEq I]

private def Axes (q : J → Bool → I → ℝ) : Prop :=
  ∀ i : I, ∃ j, q j true = Pi.single i 1 ∧ q j false = 0

omit [Fintype I] [Fintype J] in
private theorem tracks_axes {q q' : J → Bool → I → ℝ} (axes : Axes q)
    (hq : ∀ j b i, Tracks (q j b i) (q' j b i)) (i : I) :
    ∃ j t, 0 < t ∧ q j true = Pi.single i 1 ∧ q j false = 0 ∧
      q' j true = Pi.single i t ∧ q' j false = 0 := by
  obtain ⟨j, hj, hj'⟩ := axes i
  refine ⟨j, q' j true i, (hq j true i).2 (by simp [hj]), hj, hj', ?_, ?_⟩
  · funext k
    by_cases h : k = i
    · simp [h]
    simpa [h] using (hq j true k).1 (by simp [hj, h])
  · exact funext fun k => (hq j false k).1 (by simp [hj'])

/-- If the pairs `q` contain every coordinate vector paired with zero and `q'` tracks `q`
entrywise, a row vanishing on all lifted pairs of `q'` is zero. -/
private theorem spans [DecidableEq J] {q q' : J → Bool → I → ℝ} (axes : Axes q)
    (hq : ∀ j b i, Tracks (q j b i) (q' j b i)) (w : Ambient I J)
    (h : ∀ j b, w ⬝ᵥ Sum.elim (q' j b) (Pi.single j 1) = 0) : w = 0 := by
  simp only [row_pair] at h
  have hp : w ∘ .inl = 0 := funext fun i => by
    obtain ⟨j, t, ht, _, _, hj, hj'⟩ := tracks_axes axes hq i
    have hh := (h j true).trans (h j false).symm
    rw [hj, hj', add_left_inj, dotProduct_single, dotProduct_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_right ht.ne'
  exact funext (Sum.rec (congrFun hp) fun j => by simpa [hp] using h j true)

private noncomputable def floorRow (p : I → ℝ) (q : J → Bool → I → ℝ) (j : J) :=
  -min (p ⬝ᵥ q j true) (p ⬝ᵥ q j false)

omit [DecidableEq I] [Fintype J] in
private lemma above_floor (p : I → ℝ) (q : J → Bool → I → ℝ) (j : J) (b : Bool) :
    0 ≤ p ⬝ᵥ q j b + floorRow p q j := by
  cases b <;> simp [floorRow]

omit [Fintype J] in
/-- The subtracted minimum recovers ties. The distinguished axis pairs also detect
whether a row has a zero or a positive value in a given coordinate. -/
private theorem recover [Finite J] [DecidableEq J] {a a' : A → I → ℝ}
    {q q' : J → Bool → I → ℝ} (axes : Axes q)
    (ha : ∀ x i, Tracks (a x i) (a' x i)) (hq : ∀ j b i, Tracks (q j b i) (q' j b i))
    (h : ∀ L : Ambient I J →ₗ[ℝ] ℝ, (∀ z, 0 ≤ L (lifted a q z)) →
      ∃ K : Ambient I J →ₗ[ℝ] ℝ, ∀ z, Tracks (L (lifted a q z)) (K (lifted a' q' z))) :
    PreservesRows a a' q q' := by
  let := Fintype.ofFinite J
  refine ⟨ha, hq, fun p hp => ?_⟩
  obtain ⟨K, hK⟩ := h (dotProductEquiv ℝ _ (Sum.elim p (floorRow p q))) (by
    rintro (x | ⟨j, b⟩)
    · simpa [lifted, row_core] using hp x
    · simpa [lifted, row_pair] using above_floor p q j b)
  obtain ⟨w, rfl⟩ := (dotProductEquiv ℝ _).surjective K
  have H (j) (b) : Tracks (p ⬝ᵥ q j b + floorRow p q j) ((w ∘ .inl) ⬝ᵥ q' j b + w (.inr j)) := by
    simpa [lifted, row_pair] using hK (.inr (j, b))
  refine ⟨w ∘ .inl, fun i => ?_, fun x => ?_, fun j hj => ?_⟩
  · obtain ⟨j, t, ht, hj, hz, hj', hz'⟩ := tracks_axes axes hq i
    have h₁ := H j true
    have h₂ := H j false
    simp only [floorRow, hj, hz, hj', hz', dotProduct_zero,
      dotProduct_single, zero_add] at h₁ h₂
    constructor
    · intro hi
      have hh := (h₁.1 (by simp [hi])).trans (h₂.1 (by simp [hi])).symm
      exact (mul_eq_zero.mp (add_eq_right.mp hh)).resolve_right ht.ne'
    · intro hi
      have hh := h₁.2 (by simpa [min_eq_right hi.le] using hi)
      rw [h₂.1 (by simp [min_eq_right hi.le]), add_zero] at hh
      exact pos_of_mul_pos_left hh ht.le
  · simpa [lifted, row_core] using hK (.inl x)
  · exact add_right_cancel (((H j true).1 (by simp [floorRow, hj])).trans
      ((H j false).1 (by simp [floorRow, hj])).symm)

omit [Fintype I] [Fintype J] in
/-- If the pairs `q` contain every coordinate vector paired with zero and `q'` tracks `q`
entrywise, a linear endomorphism whose range contains a positive multiple of each lifted
pair of `q'` is bijective. -/
private theorem isEquiv [Finite I] [Finite J] [DecidableEq J]
    {q q' : J → Bool → I → ℝ} (axes : Axes q)
    (hq : ∀ j b i, Tracks (q j b i) (q' j b i)) (M : Ambient I J →ₗ[ℝ] Ambient I J)
    (h : ∀ j b, ∃ v, ∃ t : ℝ, 0 < t ∧ M v = t • Sum.elim (q' j b) (Pi.single j 1)) :
    Function.Bijective M := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  have hs : Function.Surjective M := LinearMap.dualMap_injective_iff.mp <|
    (injective_iff_map_eq_zero _).mpr <| (dotProductEquiv ℝ _).surjective.forall.mpr fun w hw => by
      rw [spans axes hq w fun j b => ?_, map_zero]
      obtain ⟨v, t, ht, hv⟩ := h j b
      have := LinearMap.congr_fun hw v
      simpa [hv, ht.ne'] using this
  exact ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩

omit [Fintype J] in
/-- Transfer the coordinate rows first. Their values are coordinates in the second
realization, since the axis pairs and the height rows certify full rank. -/
private theorem normalize [Finite J] [DecidableEq J] {a : A → I → ℝ} {q : J → Bool → I → ℝ}
    (axes : Axes q) (ha : ∀ x i, 0 ≤ a x i) (hq : ∀ j b i, 0 ≤ q j b i)
    (Y : Label A J → Ambient I J)
    (h : ∀ L : Ambient I J →ₗ[ℝ] ℝ, (∀ z, 0 ≤ L (lifted a q z)) →
      ∃ K : Ambient I J →ₗ[ℝ] ℝ, ∀ z, Tracks (L (lifted a q z)) (K (Y z))) :
    ∃ (a' : A → I → ℝ) (q' : J → Bool → I → ℝ) (M : Ambient I J ≃ₗ[ℝ] Ambient I J),
      PreservesRows a a' q q' ∧ ∀ z, ∃ t : ℝ, 0 < t ∧ M (Y z) = t • lifted a' q' z := by
  choose f hf using fun k => h (LinearMap.proj k) (by
    rintro (x | ⟨j, b⟩) <;> cases k <;> simp [lifted, ha, hq, Pi.single_apply, ite_nonneg])
  let s := fun j b => f (.inr j) (Y (.inr (j, b)))
  have hs (j) (b) : 0 < s j b := (hf (.inr j) (.inr (j, b))).2 (by simp [lifted])
  let a' := fun x i => f (.inl i) (Y (.inl x))
  let q' := fun j b i => (s j b)⁻¹ * f (.inl i) (Y (.inr (j, b)))
  have hq' (j b i) : Tracks (q j b i) (q' j b i) :=
    (hf (.inl i) (.inr (j, b))).scale (inv_pos.mpr (hs j b))
  have eq (z) : ∃ t : ℝ, 0 < t ∧ LinearMap.pi f (Y z) = t • lifted a' q' z := by
    rcases z with x | ⟨j, b⟩
    · refine ⟨1, one_pos, ?_⟩
      rw [one_smul]
      exact funext (Sum.rec (fun _ => rfl) fun k => (hf (.inr k) (.inl x)).1 rfl)
    refine ⟨s j b, hs j b, funext (Sum.rec (fun i => ?_) fun k => ?_)⟩
    · exact (mul_inv_cancel_left₀ (hs j b).ne' _).symm
    by_cases e : k = j
    · simp [e, s, lifted]
    simpa [lifted, e] using (hf (.inr k) (.inr (j, b))).1 (by simp [lifted, e])
  let e := LinearEquiv.ofBijective _ (isEquiv axes hq' _ fun j b => ⟨_, eq (.inr (j, b))⟩)
  refine ⟨a', q', e, recover axes (fun x i => hf (.inl i) (.inl x)) hq' fun L hL => ?_, eq⟩
  obtain ⟨K, hK⟩ := h L hL
  refine ⟨K.comp e.symm.toLinearMap, fun z => ?_⟩
  obtain ⟨t, ht, he⟩ := eq z
  have hz : e.symm (lifted a' q' z) = t⁻¹ • Y z := by
    rw [e.symm_apply_eq, map_smul, eq_inv_smul_iff₀ ht.ne']; exact he.symm
  simpa [hz] using (hK z).scale (inv_pos.mpr ht)

/-- **Projective uniqueness by lifting pairs.** In a finite set of coordinates `I`, take a
nonempty finite family `a` of nonnegative core vectors exposed by individual rows, with a
common strictly positive row, and a finite family `q` of nonnegative pairs including each
coordinate vector paired with zero. Suppose each ordering of each
pair occurs strictly under a row positive on the core. If every realization preserving
rows maps linearly back to the given vectors, up to positive rescaling of each core
vector and each whole pair, then adjoining one height coordinate per pair gives a
projectively unique polytope of dimension `card I + card J - 1`, with one vertex per
core vector and two per pair. -/
public theorem exists_projectivelyUnique_of_pairs [Fintype A] [Nonempty A] {d : ℕ}
    (a : A → I → ℝ) (q : J → Bool → I → ℝ) (hd : Fintype.card I + Fintype.card J = d + 1)
    (axes : ∀ i : I, ∃ j, q j true = Pi.single i 1 ∧ q j false = 0)
    (ha : ∀ x i, 0 ≤ a x i) (hq : ∀ j b i, 0 ≤ q j b i)
    (positive : ∃ p : I → ℝ, ∀ x, 0 < p ⬝ᵥ a x)
    (expose : ∀ x, ∃ p : I → ℝ, p ⬝ᵥ a x = 0 ∧ ∀ y, y ≠ x → 0 < p ⬝ᵥ a y)
    (order : ∀ j b, ∃ p : I → ℝ, (∀ x, 0 < p ⬝ᵥ a x) ∧ p ⬝ᵥ q j b < p ⬝ᵥ q j (!b))
    (rigid : ∀ a' q', PreservesRows a a' q q' →
      ∃ D : (I → ℝ) →ₗ[ℝ] (I → ℝ), (∀ x, ∃ t : ℝ, 0 < t ∧ D (a' x) = t • a x) ∧
        ∀ j, ∃ t : ℝ, 0 < t ∧ ∀ b, D (q' j b) = t • q j b) :
    ∃ V : Finset (EuclideanSpace ℝ (Fin d)), IsPolytopeVertexSet V ∧
      IsProjectivelyUnique V ∧ V.card = Fintype.card A + Fintype.card J * 2 := by
  classical
  obtain ⟨p, hp⟩ := positive
  let X := lifted a q
  let R (r : I → ℝ) (u : J → ℝ) := dotProductEquiv ℝ _ (Sum.elim r u)
  have core (r u x) : R r u (X (.inl x)) = r ⬝ᵥ a x := by simp [R, X, lifted]
  have pair (r u j b) : R r u (X (.inr (j, b))) = r ⬝ᵥ q j b + u j := by
    simp [R, X, lifted]
  have gap (r j b) : 0 < r ⬝ᵥ q j b + (floorRow r q j + 1) := by
    linarith [above_floor r q j b]
  have hex (z) : ∃ L : Ambient I J →ₗ[ℝ] ℝ, L (X z) = 0 ∧ ∀ w, w ≠ z → 0 < L (X w) := by
    rcases z with x | ⟨j, b⟩
    · obtain ⟨r, hr, hr'⟩ := expose x
      refine ⟨R r fun k => floorRow r q k + 1, (core ..).trans hr, ?_⟩
      rintro (y | ⟨k, c⟩) hn
      · rw [core]; exact hr' y (mt (congrArg Sum.inl) hn)
      · rw [pair]; exact gap r k c
    obtain ⟨r, hr, hr'⟩ := order j b
    refine ⟨R r fun k => if k = j then -(r ⬝ᵥ q j b) else floorRow r q k + 1,
      by simp [pair], ?_⟩
    rintro (y | ⟨k, c⟩) hn
    · rw [core]; exact hr y
    rw [pair]
    split_ifs with h
    · subst k
      have hc : c = !b := Bool.eq_not.mpr fun hc => hn (by rw [hc])
      rw [hc]
      linarith
    · exact gap r k c
  have self (j b i) : Tracks (q j b i) (q j b i) := ⟨id, id⟩
  suffices ∃ V : Finset (EuclideanSpace ℝ (Fin d)), IsPolytopeVertexSet V ∧
      IsProjectivelyUnique V ∧ V.card = Fintype.card (Label A J) by simpa [Label] using this
  apply exists_projectivelyUnique_of_rigid X (by simp [Ambient, hd])
    ((dotProductEquiv ℝ _).surjective.forall.mpr fun w hw => by
      rw [spans axes self w fun j b => hw (.inr (j, b)), map_zero])
    (R p fun j => floorRow p q j + 1) (by
      rintro (x | ⟨j, b⟩)
      · rw [core]; exact hp x
      · rw [pair]; exact gap p j b) hex
  intro Y hY
  obtain ⟨a', q', e, he, he'⟩ := normalize axes ha hq Y hY
  obtain ⟨D, hD, hD'⟩ := rigid a' q' he
  choose s hs hs' using hD'
  let M : Ambient I J →ₗ[ℝ] Ambient I J := .pi <| Sum.elim
    (fun i => .proj i ∘ₗ D ∘ₗ .funLeft ℝ ℝ .inl) fun j => s j • .proj (.inr j)
  have hm (j b) : M (Sum.elim (q' j b) (Pi.single j 1)) =
      s j • Sum.elim (q j b) (Pi.single j 1) := by
    refine funext (Sum.rec (congrFun (hs' j b)) fun k => ?_)
    by_cases h : k = j <;> simp [M, h]
  have hb := isEquiv axes self M fun j b => ⟨_, s j, hs j, hm j b⟩
  refine ⟨e.trans (LinearEquiv.ofBijective M hb), fun z => ?_⟩
  obtain ⟨t, ht, h⟩ := he' z
  simp only [LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply, h, map_smul]
  rcases z with x | ⟨j, b⟩
  · obtain ⟨r, hr, h⟩ := hD x
    refine ⟨t * r, mul_pos ht hr, ?_⟩
    rw [mul_smul]
    exact congrArg (t • ·) (funext (Sum.rec (congrFun h) fun k => by simp [M, X, lifted]))
  exact ⟨t * s j, mul_pos ht (hs j), by simp only [X, lifted, hm, mul_smul]⟩

end MathlibExt.Geometry.Polytope.ProjectiveRigidity
