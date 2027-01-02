/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.TestableSubgroups

/-!
# Extending compatibility of lifts under refinement
-/

@[expose] public section

open MathlibExt.GroupTheory.Shortening.Internal

open Set Filter

namespace MathlibExt.GroupTheory.TreeAction.Internal.Approx

variable {G : Type*} [Group G] {N : Approx G} {A B C E D : Subgroup G}
  {a : N.Lift A} {b : N.Lift B} {g : G}

-- Testability is preserved by conjugation.
theorem Testable.conj (h : Testable E) (t : G) :
    Testable (E.map (MulAut.conj t).toMonoidHom) := by
  let e := MulAut.conj t
  obtain ⟨hc, hn, x, hx, hi⟩ := h
  refine ⟨?_, ?_, _, Subgroup.mem_map_of_mem e.toMonoidHom hx, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hc x hx y hy).map e
  · intro hf
    obtain ⟨S, hs, hfin⟩ := (Subgroup.fg_iff _).mp hf
    have he : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
      apply MonoidHom.ext; exact e.symm_apply_apply
    refine hn ((Subgroup.fg_iff _).mpr ⟨e.symm.toMonoidHom '' S, ?_, hfin.image _⟩)
    rw [← MonoidHom.map_closure, hs, Subgroup.map_map, he, Subgroup.map_id]
  · intro h
    obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    exact hi (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn,
      e.injective (by rw [map_pow, map_one]; exact he)⟩)

-- Compatibility of lifts is symmetric.
theorem Compatible.symm (h : Compatible a b) : Compatible b a := by
  intro g E he hE hA
  have hB : (E.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom ≤ B := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ ∈ B
    rw [inv_inv, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]; exact hE hx
  filter_upwards [h _ _ (he.conj g) hA hB, N.inv g] with i hi hg x hx
  have hh := hi _ (Subgroup.mem_map_of_mem (MulAut.conj g).toMonoidHom hx)
  change b.val (g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹) i = N.rep g⁻¹ i * a.val (g * x * g⁻¹) i *
    (N.rep g⁻¹ i)⁻¹ at hh
  rw [inv_inv, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right, hg] at hh
  rw [hh]; group

-- Simultaneous agreement on generators gives alignment on their closure.
theorem align_of_generators {S : Set G} (hs : Subgroup.closure S = E)
    (hA : E ≤ A) (hB : E.map (MulAut.conj g).toMonoidHom ≤ B)
    (h : ∀ᶠ i in N.l, ∀ x ∈ S, b.val (g * x * g⁻¹) i = N.rep g i * a.val x i * (N.rep g i)⁻¹) :
    Align a b g E := by
  subst E
  let c := (MulAut.conj g).toMonoidHom
  have hle (x : G) (hx : x ∈ Subgroup.closure S) := hB (Subgroup.mem_map_of_mem c hx)
  filter_upwards [h] with i hi x hx
  change b.val (c x) i = N.rep g i * a.val x i * (N.rep g i)⁻¹
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact hi _ hx
  | one => rw [map_one, a.one, b.one, mul_one, mul_inv_cancel]
  | mul x y hx hy h₁ h₂ =>
    rw [map_mul, b.mul _ (hle x hx) _ (hle y hy), a.mul _ (hA hx) _ (hA hy), h₁, h₂]; group
  | inv x hx h₁ => rw [map_inv, b.inv _ (hle x hx), a.inv _ (hA hx), h₁]; group

private theorem Align.extend (h : Align a b g D) (hA : E ≤ A)
    (hB : E.map (MulAut.conj g).toMonoidHom ≤ B) {S : Set G} (hf : S.Finite)
    (he : Subgroup.closure (S ∪ (D : Set G)) = E) : Align a b g E := by
  have hs : S ⊆ E := by rw [← he]; exact subset_union_left.trans Subgroup.subset_closure
  have hh : ∀ᶠ i in N.l, ∀ x ∈ S, b.val (g * x * g⁻¹) i = N.rep g i * a.val x i * (N.rep g i)⁻¹ :=
    hf.eventually_all.mpr fun x hx => a.align_single b g x (hA (hs hx))
      (hB (Subgroup.mem_map_of_mem _ (hs hx)))
  apply align_of_generators he hA hB
  filter_upwards [hh, h] with i h₁ h₂ x hx
  exact hx.elim (h₁ x) (h₂ x)

-- Reduction of testable subgroups to the marks up to finite generation.
def Reduces (A : Subgroup G) (M : Set (Subgroup G)) : Prop :=
  ∀ E : Subgroup G, Testable E → E ≤ A → ∃ C ∈ M, ∃ t ∈ A, ∃ D : Subgroup G,
    Testable D ∧ D ≤ E ∧ D.map (MulAut.conj t).toMonoidHom ≤ C ∧
      ∃ S : Set G, S.Finite ∧ Subgroup.closure (S ∪ (D : Set G)) = E

-- Enlarge the alignment domain using relative reduction to the marks.
theorem Compatible.enlarge {M : Set (Subgroup G)} (hr : Reduces A M)
    (h : ∀ C ∈ M, ∃ c : N.Lift C, Compatible c b ∧
      ∀ᶠ i in N.l, ∀ x ∈ C, a.val x i = c.val x i) : Compatible a b := by
  intro g E he hA hB
  obtain ⟨C, hC, t, ht, D, hD, hd, hdC, S, hf, hs⟩ := hr E he hA
  obtain ⟨c, hc, hac⟩ := h C hC
  have hle : (D.map (MulAut.conj t).toMonoidHom).map
      (MulAut.conj (g * t⁻¹)).toMonoidHom ≤ B := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change g * t⁻¹ * (t * x * t⁻¹) * (g * t⁻¹)⁻¹ ∈ B
    rw [show g * t⁻¹ * (t * x * t⁻¹) * (g * t⁻¹)⁻¹ = g * x * g⁻¹ by group]
    exact hB (Subgroup.mem_map_of_mem _ (hd hx))
  refine Align.extend (D := D) ?_ hA hB hf hs
  filter_upwards [hc _ _ (hD.conj t) hdC hle, hac, N.mul g t⁻¹, N.inv t, a.near t ht]
    with i hi hac hg ht' ha x hx
  have hm := Subgroup.mem_map_of_mem (MulAut.conj t).toMonoidHom hx
  have hh := hi _ hm
  rw [← hac _ (hdC hm), hg, ht'] at hh
  change b.val (g * t⁻¹ * (t * x * t⁻¹) * (g * t⁻¹)⁻¹) i =
    N.rep g i * (N.rep t i)⁻¹ * a.val (t * x * t⁻¹) i * (N.rep g i * (N.rep t i)⁻¹)⁻¹ at hh
  have hxa := hA (hd hx)
  rw [show g * t⁻¹ * (t * x * t⁻¹) * (g * t⁻¹)⁻¹ = g * x * g⁻¹ by group,
    a.mul _ (A.mul_mem ht hxa) _ (A.inv_mem ht), a.mul _ ht _ hxa, a.inv _ ht, ha] at hh
  rw [hh]; group

end MathlibExt.GroupTheory.TreeAction.Internal.Approx
