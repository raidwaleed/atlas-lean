/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Basic
public import MathlibExt.GroupTheory.Kourovka13Problem12.Descent
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group

/-!
# Finite presentations for quasiconvex subgroups and centralizers

Centralizers of elements of hyperbolic groups are quasiconvex by H. Short, *Groups and combings*,
preprint (1990).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open Subgroup MulAction

universe u

variable {G : Type u} [Group G] {ι : Type*} [Finite ι] (P : Group.Generators G ι)
    {δ : ℝ} (hδ : @Metric.IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ)
    {c : ℕ} (hc : 2 * δ ≤ c)

/- Uniform bound on distance to `H` along word geodesics starting at one and ending in `H`. -/
def SegmentBound (H : Subgroup G) (B : ℕ) : Prop :=
  ∀ x : H, ∀ p : G, wd P 1 p + wd P p x.val = wd P 1 x.val → ∃ y : H, wd P p y.val ≤ B

include hδ hc

/- The centralizer of a finite set in a hyperbolic group is quasiconvex. -/
theorem centralizer_segment (S : Set G) (hS : S.Finite) :
    ∃ B : ℕ, SegmentBound P (centralizer S) B := by
  classical
  let f (p : G) (s : S) := p⁻¹ * (s.val * p)
  let T := {p : G | ∀ s : S, P.wordLength (f p s) ≤ P.wordLength s.val + c}
  have : Finite S := hS.to_subtype
  have hfin : (f '' T).Finite := by
    let B (s : S) := {g | P.wordLength g ≤ P.wordLength s.val + c}
    have hi (s : S) : Finite (B s) := (ball_finite P _).to_subtype
    refine (Set.finite_range (fun h : ∀ s : S, B s => fun s => (h s).val)).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨fun s => ⟨_, hp s⟩, rfl⟩
  obtain ⟨U, -, hu, he⟩ := hfin.exists_subset_finite_image_eq (Set.Subset.refl _)
  obtain ⟨B, hb⟩ := (hu.image P.wordLength).bddAbove
  refine ⟨B, fun x p hp => ?_⟩
  have hpt : p ∈ T := by
    intro s
    have lhs := wd_triangle P 1 s.val (s.val * p)
    have rhs := wd_triangle P x.val (s.val * x.val) (s.val * p)
    have hx : wd P x.val (s.val * x.val) = P.wordLength s.val := by
      rw [mem_centralizer_iff.mp x.property s.val s.property, wd, inv_mul_cancel_left]
    rw [hx, wd_mul_left, wd_comm P x.val p] at rhs
    rw [show wd P 1 s.val = P.wordLength s.val by simp [wd],
      show wd P s.val (s.val * p) = wd P 1 p by simp [wd]] at lhs
    have h := four_point P hδ hc 1 p x.val (s.val * p)
    change wd P p (s.val * p) ≤ _
    omega
  obtain ⟨q, hq, heq⟩ := (show f p ∈ f '' U by rw [he]; exact Set.mem_image_of_mem _ hpt)
  have hcomm : p * q⁻¹ ∈ centralizer S := by
    rw [mem_centralizer_iff]
    intro s hs
    have eq : q⁻¹ * (s * q) = p⁻¹ * (s * p) := congrFun heq ⟨s, hs⟩
    calc s * (p * q⁻¹) = p * (p⁻¹ * (s * p)) * q⁻¹ := by group
      _ = _ := by rw [← eq]; group
  refine ⟨⟨p * q⁻¹, hcomm⟩, ?_⟩
  change wd P p (p * q⁻¹) ≤ B
  rw [wd, inv_mul_cancel_left, P.wordLength_inv]
  exact hb ⟨q, hq, rfl⟩

omit [Finite ι] in
/- In a Rips graph of a quasiconvex subgroup, every nonidentity vertex has a lower neighbour
adjacent to all of its neighbours of no greater rank. -/
private theorem lower_neighbour {H : Subgroup G} {B : ℕ} (hb : SegmentBound P H B)
    (x : H) (hx : x ≠ 1) :
    ∃ y : H, wd P 1 y.val < wd P 1 x.val ∧
      ∀ z : H, wd P 1 z.val ≤ wd P 1 x.val → wd P x.val z.val ≤ 2 * (B + c + 1) →
        wd P y.val z.val ≤ 2 * (B + c + 1) := by
  let R := B + c + 1
  let L := wd P 1 x.val
  have hpos : 0 < L := Nat.pos_of_ne_zero (by simpa [L, wd] using hx)
  by_cases h : L ≤ R
  · refine ⟨1, by simpa [L, wd] using hpos, ?_⟩
    intro z hz _
    change wd P 1 z.val ≤ _
    exact hz.trans (h.trans (by unfold R; omega))
  obtain ⟨σ, h0, h1, hσ⟩ := exists_geodesic P 1 x.val
  let p := σ (L - R)
  have hleft : wd P 1 p = L - R := by
    simpa only [h0, Nat.sub_zero] using hσ 0 (L - R) (Nat.zero_le _) (Nat.sub_le _ _)
  have hright : wd P p x.val = R := by
    have hh := hσ (L - R) L (Nat.sub_le _ _) le_rfl
    have h1' : σ L = x.val := h1
    rw [h1', Nat.sub_sub_self (by omega)] at hh
    exact hh
  obtain ⟨y, hy⟩ := hb x p (by rw [hleft, hright]; exact Nat.sub_add_cancel (by omega))
  refine ⟨y, ?_, fun z hz hzx => ?_⟩
  · have hh := wd_triangle P 1 p y.val
    change _ < L
    unfold R at *
    omega
  have hf := four_point P hδ hc 1 p x.val z.val
  have ht := wd_triangle P y.val p z.val
  rw [wd_comm P y.val p] at ht
  unfold R L at *
  omega

/- A quasiconvex subgroup of a hyperbolic group acts freely on a Rips graph of itself which has
a peak-reduction rank. -/
theorem rips_of_segment_bound {H : Subgroup G} {B : ℕ} (hb : SegmentBound P H B) :
    ∃ C : ActionComplex H H, Nonempty C.Descent ∧ (∀ x : H, Finite (stabilizer H x)) ∧
      ∀ x y : H, wd P x.val y.val ≤ c → C.R x y := by
  let R (x y : H) := wd P x.val y.val ≤ 2 * (B + c + 1)
  let r (x : H) := wd P 1 x.val
  have hr (x : H) : R x x := by simp [R, wd]
  have hs (x y) (h : R x y) : R y x := by unfold R; rwa [wd_comm]
  have hi (g x y : H) (h : R x y) : R (g • x) (g • y) := by
    change wd P (g.val * x.val) (g.val * y.val) ≤ _
    rwa [wd_mul_left]
  have root (x : H) : r x = 0 ↔ x = 1 := by simp [r, wd]
  have down (x : H) (hx : x ≠ 1) :
      ∃ u, r u < r x ∧ R u x ∧ ∀ y, r y ≤ r x → R x y → R u y := by
    obtain ⟨u, hu, hd⟩ := lower_neighbour P hδ hc hb x hx
    exact ⟨u, hu, hd x le_rfl (hr x), hd⟩
  have reach (x : H) : Relation.ReflTransGen R 1 x := by
    induction x using (measure r).wf.induction with
    | h x ih =>
      by_cases hx : x = 1
      · rw [hx]
      obtain ⟨u, hu, hux, -⟩ := down x hx
      exact (ih u hu).tail hux
  have conn (x y : H) : Relation.ReflTransGen R x y := by
    have ht := reach (x⁻¹ * y)
    have h' := Relation.ReflTransGen.lift (p := R) (fun t => x • t) (hi x) _ _ ht
    change Relation.ReflTransGen R (x * 1) (x * (x⁻¹ * y)) at h'
    simpa only [mul_one, mul_inv_cancel_left] using h'
  have hstab (x : H) : Finite (stabilizer H x) := by
    have he : stabilizer H x = ⊥ := by
      ext g
      rw [mem_stabilizer_iff, smul_eq_mul, mul_eq_right, mem_bot]
    rw [he]; infer_instance
  have small (x y : H) : Group.FG (stabilizer H x ⊓ stabilizer H y : Subgroup H) := by
    have : Finite (stabilizer H x) := hstab x
    have : Finite (stabilizer H x ⊓ stabilizer H y : Subgroup H) :=
      Finite.of_injective (Subgroup.inclusion inf_le_left) (Subgroup.inclusion_injective _)
    infer_instance
  have hfin : ∃ S : Set H, S.Finite ∧ ∀ x y z, R x y → R y z → R x z →
      ∃ g : H, g • x ∈ S ∧ g • y ∈ S ∧ g • z ∈ S := by
    refine ⟨{g | P.wordLength g.val ≤ 2 * (B + c + 1)},
      (ball_finite P _).preimage H.subtype_injective.injOn, ?_⟩
    intro x y z hxy _ hxz
    exact ⟨x⁻¹, hr x, hxy, hxz⟩
  let C : ActionComplex H H := ⟨R, hr, hs, hi, conn, hfin, fun x y _ => small x y⟩
  refine ⟨C, ⟨⟨r, ?_, ?_⟩⟩, hstab, fun x y h => h.trans (by omega)⟩
  · intro x y hxy he hne
    have hx : x ≠ 1 := by
      intro h
      exact hne (h.trans ((root y).mp (he.symm.trans ((root x).mpr h))).symm)
    obtain ⟨u, hu, hux, h'⟩ := down x hx
    exact ⟨u, hux, h' y he.ge hxy, hu⟩
  intro x y z hxy hy hxz hz
  have hx : x ≠ 1 := fun h => (Nat.not_lt_zero _ ((root x).mpr h ▸ hy))
  obtain ⟨u, hu, hux, h'⟩ := down x hx
  exact (Relation.ReflTransGen.single ⟨hs _ _ (h' y hy.le (hs _ _ hxy)), hux, hu⟩).tail
    ⟨h' z hz.le (hs _ _ hxz), hxz, hz⟩

/- A quasiconvex subgroup of a hyperbolic group is finitely presented. -/
private theorem fp_of_segment_bound {H : Subgroup G} {B : ℕ} (hb : SegmentBound P H B) :
    Group.IsFinitelyPresented H := by
  obtain ⟨C, ⟨D⟩, hs, -⟩ := rips_of_segment_bound P hδ hc hb
  exact C.finitelyPresented D.integrable fun x => by have := hs x; infer_instance

omit hδ hc in
/- The common centralizer of any finite set in a word-hyperbolic group is finitely presented. -/
theorem fp_centralizer (hG : Group.IsHyperbolic G) (S : Set G) (hS : S.Finite) :
    Group.IsFinitelyPresented (centralizer S) := by
  obtain ⟨ι, hι, Q, δ, hδ⟩ := hG
  obtain ⟨c, hc⟩ : ∃ c : ℕ, 2 * δ ≤ c := exists_nat_ge _
  obtain ⟨B, hb⟩ := centralizer_segment Q hδ hc S hS
  exact fp_of_segment_bound Q hδ hc hb

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
