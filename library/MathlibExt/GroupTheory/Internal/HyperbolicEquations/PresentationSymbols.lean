/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.PresentationStage

/-!
# Canonical lifts of marked groups to partial presentations
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Set Filter

namespace MathlibExt.GroupTheory.Shortening.Internal.Presentation

open Words Approx

variable {F : Type*} [Group F] (K : Subgroup F) [K.Normal] {H : Set (Subgroup F)}

-- A chosen representative in the marked subgroup when one exists.
noncomputable def preimage (A : H) (x : F ⧸ K) : A.val := by
  classical
  exact if h : x ∈ A.val.map (QuotientGroup.mk' K) then
    ⟨(Subgroup.mem_map.mp h).choose, (Subgroup.mem_map.mp h).choose_spec.1⟩ else 1

private theorem preimage_eq (A : H) (x : F ⧸ K) (hx : x ∈ A.val.map (QuotientGroup.mk' K)) :
    QuotientGroup.mk' K (preimage K A x) = x := by
  rw [preimage, dite_eq_left hx]; exact (Subgroup.mem_map.mp hx).choose_spec.2

variable {K}

private theorem marked_eq (s : Stage K H) (A : H) (a b : A.val)
    (he : QuotientGroup.mk' K a = QuotientGroup.mk' K b) :
    evalAt s (letter A a) = evalAt s (letter A b) := by
  have ht : (letter A a)⁻¹ * letter A b ∈ tables K H := by
    refine Or.inr ⟨A, Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure
      (mem_range_self _))) (Subgroup.subset_closure (mem_range_self _)), ?_⟩
    rw [map_mul, map_inv, read_letter, read_letter]
    exact QuotientGroup.eq.mp he
  have h := table ht s
  rwa [map_mul, map_inv, inv_mul_eq_one] at h

private theorem marked_mul (s : Stage K H) (A : H) (a b : A.val) :
    evalAt s (letter A (a * b)) = evalAt s (letter A a) * evalAt s (letter A b) := by
  have ht (x : A.val) : letter A x ∈ Subgroup.closure (range (letter A)) :=
    Subgroup.subset_closure (mem_range_self _)
  have hm : (letter A (a * b))⁻¹ * (letter A a * letter A b) ∈ tables K H := by
    refine Or.inr ⟨A, Subgroup.mul_mem _ (Subgroup.inv_mem _ (ht _))
      (Subgroup.mul_mem _ (ht _) (ht _)), ?_⟩
    rw [map_mul, map_inv, map_mul, read_letter, read_letter, read_letter, Subgroup.coe_mul,
      inv_mul_cancel]; exact K.one_mem
  have h := table hm s
  rwa [map_mul, map_inv, map_mul, inv_mul_eq_one] at h

variable (K)

-- Lift the image of a mark using its own letters at every stage.
noncomputable def mark (A : H) : (net K H).Lift (A.val.map (QuotientGroup.mk' K)) where
  val x s := evalAt s (letter A (preimage K A x))
  mul := by
    intro x hx y hy s
    rw [← marked_mul]
    apply marked_eq
    rw [preimage_eq _ _ _ ((A.val.map _).mul_mem hx hy), Subgroup.coe_mul, map_mul,
      preimage_eq _ _ _ hx, preimage_eq _ _ _ hy]
  near := by
    intro x hx
    exact eventually_eq (K := K) (x := letter A (preimage K A x)) (y := base H (rep K x))
      (by rw [read_letter, read_base, preimage_eq _ _ _ hx, rep_eq])

variable {K}

-- The marked lift evaluated on the image of a subgroup element.
theorem mark_at (s : Stage K H) (A : H) (a : A.val) :
    (mark K A).val (QuotientGroup.mk' K a) s = evalAt s (letter A a) :=
  marked_eq s A _ _ (preimage_eq _ _ _ (Subgroup.mem_map_of_mem _ a.property))

-- The link given by the transported subgroup and its two marked images.
private noncomputable def link (A B : H) (g : F ⧸ K) (E : Subgroup (F ⧸ K)) : Link H where
  source := A
  target := B
  connector := base H (rep K g)
  pairs := {p | QuotientGroup.mk' K p.1 ∈ E ∧
    g * QuotientGroup.mk' K p.1 * g⁻¹ = QuotientGroup.mk' K p.2}

private theorem link_valid (A B : H) (g : F ⧸ K) (E : Subgroup (F ⧸ K)) (h : Testable E)
    (ha : E ≤ A.val.map (QuotientGroup.mk' K))
    (hb : E.map (MulAut.conj g).toMonoidHom ≤ B.val.map (QuotientGroup.mk' K)) :
    Valid K H (link A B g E) := by
  let q := QuotientGroup.mk' K
  obtain ⟨hc, hn, a, hE, hi⟩ := h
  constructor
  · rintro _ ⟨p, ⟨hp, he⟩, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap]
    apply (QuotientGroup.eq_one_iff _).mp
    change q (Words.read H ((link A B g E).rel p)) = 1
    simp only [Link.rel, link, map_mul, map_inv, read_letter, read_base, q, rep_eq, mul_inv_eq_one]
    exact he
  · refine ⟨rep K a, ?_, E, ⟨hc, hn, a, hE, hi⟩, ha, ?_, ?_, ?_⟩
    · rintro p ⟨hp, -⟩
      apply (QuotientGroup.eq_one_iff _).mp
      change q (_ * _ * (_ * _)⁻¹) = 1
      rw [map_mul, map_inv, map_mul, map_mul, mul_inv_eq_one, show q (rep K a) = a from rep_eq _ _]
      exact hc _ hp _ hE
    · change E.map
        (MulAut.conj (QuotientGroup.mk' K (Words.read H (base H (rep K g))))).toMonoidHom ≤ _
      rw [read_base, rep_eq]; exact hb
    · rwa [rep_eq]
    · rwa [rep_eq]

-- The canonical lifts of two marks are compatible.
theorem compatible (A B : H) (K : Subgroup F) [K.Normal] : Compatible (mark K A) (mark K B) := by
  intro g E h ha hb
  filter_upwards [eventually_link (link_valid A B g E h ha hb)] with s hs x hx
  let y := g * x * g⁻¹
  have hy : y ∈ B.val.map (QuotientGroup.mk' K) := hb (Subgroup.mem_map_of_mem _ hx)
  let p := (preimage K A x, preimage K B y)
  have hp : p ∈ (link A B g E).pairs := by
    change QuotientGroup.mk' K (preimage K A x) ∈ E ∧
      g * QuotientGroup.mk' K (preimage K A x) * g⁻¹ = QuotientGroup.mk' K (preimage K B y)
    rw [preimage_eq _ _ _ (ha hx), preimage_eq _ _ _ hy]; exact ⟨hx, rfl⟩
  have hh := hs p hp
  change evalAt s (base H (rep K g) * letter A p.1 * (base H (rep K g))⁻¹ *
    (letter B p.2)⁻¹) = 1 at hh
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_inv] at hh
  exact hh.symm

end MathlibExt.GroupTheory.Shortening.Internal.Presentation
