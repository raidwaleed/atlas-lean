/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Ordered Borel graphs for sections of size at most two -/

open Set

namespace TwoPointSections

/-- Separate the two-point sections before projecting the remaining singletons. -/
private lemma measurableSet_projection {G : Set (ℝ × ℝ)} (hG : MeasurableSet G)
    (h₂ : ∀ x a b c, (x, a) ∈ G → (x, b) ∈ G → (x, c) ∈ G → a = b ∨ a = c ∨ b = c) :
    MeasurableSet (Prod.fst '' G) := by
  let D := {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ G ∧ (p.1, p.2.2) ∈ G ∧ p.2.1 < p.2.2}
  have hD : MeasurableSet D :=
    (hG.preimage (measurable_fst.prodMk measurable_snd.fst)).inter
      ((hG.preimage (measurable_fst.prodMk measurable_snd.snd)).inter
        (measurableSet_lt measurable_snd.fst measurable_snd.snd))
  have hinj : InjOn Prod.fst D := by
    rintro ⟨x, a, b⟩ ⟨ha, hb, hab⟩ ⟨y, c, d⟩ ⟨hc, hd, hcd⟩ h
    change x = y at h
    subst y
    change a < b at hab
    change c < d at hcd
    have hc' := (h₂ x a b c ha hb hc).resolve_left hab.ne
    have hd' := (h₂ x a b d ha hb hd).resolve_left hab.ne
    grind
  let T := Prod.fst '' D
  have hT : MeasurableSet T := hD.image_of_measurable_injOn measurable_fst hinj
  let U := G \ Prod.fst ⁻¹' T
  have hU : MeasurableSet U := hG.diff (hT.preimage measurable_fst)
  have hinjU : InjOn Prod.fst U := by
    rintro ⟨x, a⟩ ⟨ha, hx⟩ ⟨y, b⟩ ⟨hb, _⟩ h
    change x = y at h
    subst y
    change x ∉ T at hx
    rcases lt_trichotomy a b with h | rfl | h
    · exact (hx ⟨(x, a, b), ⟨ha, hb, h⟩, rfl⟩).elim
    · rfl
    · exact (hx ⟨(x, b, a), ⟨hb, ha, h⟩, rfl⟩).elim
  have heq : Prod.fst '' G = T ∪ Prod.fst '' U := by
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      exact or_iff_not_imp_left.mpr fun hx => ⟨p, ⟨hp, hx⟩, rfl⟩
    · refine union_subset ?_ (image_mono sdiff_subset)
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨(p.1, p.2.1), hp.1, rfl⟩
  rw [heq]
  exact hT.union (hU.image_of_measurable_injOn measurable_fst hinjU)

/-- If a Borel subset of the real plane has at most two points in each vertical section,
its first projection is Borel. On this projection with its induced measurable structure,
two ordered Borel functions have graphs whose union is the given set. They coincide on
singleton sections. -/
public theorem ordered_borel_graphs (G : Set (ℝ × ℝ)) (hG : MeasurableSet G)
    (h₂ : ∀ x a b c, (x, a) ∈ G → (x, b) ∈ G → (x, c) ∈ G → a = b ∨ a = c ∨ b = c) :
    let S := Prod.fst '' G
    MeasurableSet S ∧ ∃ f g : S → ℝ, Measurable f ∧ Measurable g ∧ (∀ x, f x ≤ g x) ∧
      G = (range fun x : S => (x.val, f x)) ∪ (range fun x : S => (x.val, g x)) := by
  intro S
  have endpoints (x : S) : ∃ a b : ℝ, a ≤ b ∧ ∀ y, (x.val, y) ∈ G ↔ y = a ∨ y = b := by
    obtain ⟨⟨u, a⟩, ha, hu⟩ := x.property
    change u = x.val at hu
    subst u
    by_cases h : ∀ b, (x.val, b) ∈ G → b = a
    · refine ⟨a, a, le_rfl, fun y => ?_⟩
      rw [or_self]
      exact ⟨h y, fun hy => hy.symm ▸ ha⟩
    push Not at h
    obtain ⟨b, hb, hba⟩ := h
    have pair (y : ℝ) : (x.val, y) ∈ G ↔ y = a ∨ y = b := by
      constructor
      · intro hy
        exact ((h₂ _ a b y ha hb hy).resolve_left hba.symm).imp Eq.symm Eq.symm
      · rintro (rfl | rfl)
        · exact ha
        · exact hb
    rcases le_total a b with h | h
    · exact ⟨a, b, h, pair⟩
    · exact ⟨b, a, h, fun y => (pair y).trans or_comm⟩
  choose f g hfg hmem using endpoints
  have hit (B : Set ℝ) (hB : MeasurableSet B) : MeasurableSet {x | f x ∈ B ∨ g x ∈ B} := by
    have hp := measurableSet_projection (hG.inter (hB.preimage measurable_snd))
      (fun x a b c ha hb hc => h₂ x a b c ha.1 hb.1 hc.1)
    have heq : {x | f x ∈ B ∨ g x ∈ B} = Subtype.val ⁻¹' (Prod.fst '' (G ∩ Prod.snd ⁻¹' B)) := by
      ext x
      simp [mem_image, Prod.exists, hmem, or_and_right, exists_or]
    rw [heq]
    exact hp.preimage measurable_subtype_coe
  refine ⟨measurableSet_projection hG h₂, f, g, ?_, ?_, hfg, ?_⟩
  · apply measurable_of_Iio
    intro t
    convert hit (Iio t) measurableSet_Iio using 1
    ext x
    exact (or_iff_left_of_imp (fun h => lt_of_le_of_lt (hfg x) h)).symm
  · apply measurable_of_Ioi
    intro t
    convert hit (Ioi t) measurableSet_Ioi using 1
    ext x
    exact (or_iff_right_of_imp (fun h => lt_of_lt_of_le h (hfg x))).symm
  · apply Subset.antisymm
    · rintro ⟨x, y⟩ hy
      let z : S := ⟨x, (x, y), hy, rfl⟩
      rcases (hmem z y).mp hy with h | h
      · exact Or.inl ⟨z, Prod.ext rfl h.symm⟩
      · exact Or.inr ⟨z, Prod.ext rfl h.symm⟩
    · rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact (hmem x _).mpr (Or.inl rfl)
      · exact (hmem x _).mpr (Or.inr rfl)

end TwoPointSections
