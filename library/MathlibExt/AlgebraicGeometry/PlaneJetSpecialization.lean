/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.PlaneTaylorCoefficients
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Specializing interpolation conditions

Start with a solution after embedding the coefficient ring in a field. Eliminate
using only pivots that remain nonzero under a second map into a domain. Cross
multiplication works in the original coefficient ring. The remaining vectors have
distinct distinguished monomials whose coefficients stay nonzero after specialization.
When no pivot remains, each of these vectors specializes to a solution.
-/

@[expose] public section

namespace MathlibExt

variable {A B K : Type*} [CommRing A] [CommRing B] [Field K]

/-- Translating a plane polynomial and taking a coefficient commute with a ring map,
as follows from `MvPolynomial.coeff_map` and substitution on the two variables. -/
theorem planeJet_map (φ : A →+* B) (p : Fin 2 → A) (i j : ℕ) (g : MvPolynomial (Fin 2) A) :
    planeJet (φ ∘ p) i j (MvPolynomial.map φ g) = φ (planeJet p i j g) := by
  have h : (planeShift (φ ∘ p)).toRingHom.comp (MvPolynomial.map φ) =
      (MvPolynomial.map φ).comp (planeShift p).toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro a <;> simp [planeShift]
  have hh : planeShift (φ ∘ p) (MvPolynomial.map φ g) = MvPolynomial.map φ (planeShift p g) :=
    DFunLike.congr_fun h g
  change (planeShift (φ ∘ p) (MvPolynomial.map φ g)).coeff _ = _
  rw [hh, MvPolynomial.coeff_map]
  rfl

/-- The strict degree bound passes through coefficient maps by `MvPolynomial.coeff_map`. -/
theorem DegreeBelow.map {d : ℕ} {g : MvPolynomial (Fin 2) A} (h : DegreeBelow d g)
    (φ : A →+* B) : DegreeBelow d (MvPolynomial.map φ g) := by
  intro i j hij
  rw [MvPolynomial.coeff_map, h i j hij, map_zero]

private theorem successive_span {V ι : Type*} [AddCommGroup V] [Module K V] [DecidableEq ι]
    {s : Finset ι} {v w : ι → V} {i : ι} {l : V →ₗ[K] K} {f : V}
    (hf : f ∈ Submodule.span K (v '' (s : Set ι))) (hl : l f = 0) (hi : l (v i) ≠ 0)
    (hw : ∀ j, w j = l (v i) • v j - l (v j) • v i) :
    f ∈ Submodule.span K (w '' (↑(s.erase i) : Set ι)) := by
  let t : V →ₗ[K] V := l (v i) • LinearMap.id - l.smulRight (v i)
  have h : t f ∈ Submodule.map t (Submodule.span K (v '' (s : Set ι))) :=
    Submodule.mem_map.mpr ⟨f, hf, rfl⟩
  rw [Submodule.map_span, Set.image_image] at h
  apply (Submodule.smul_mem_iff _ hi).mp
  rw [show l (v i) • f = t f by simp [t, hl]]
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨j, hj, rfl⟩
  by_cases e : j = i
  · subst j
    simp [t]
  · exact Submodule.subset_span ⟨j, Finset.mem_erase.mpr ⟨e, hj⟩, hw j⟩

variable {ι : Type*} [IsDomain B]

private theorem specialize_aux {e : A →+* K} (he : Function.Injective e) (φ : A →+* B)
    {d : ℕ} {p : ι → Fin 2 → A} {m : ι → ℕ} {f : MvPolynomial (Fin 2) K}
    (hf : f ≠ 0) (hp : ∀ i, VanishesTo (e ∘ p i) (m i) f)
    {s : Finset (Fin 2 →₀ ℕ)} (v : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) A)
    (hs : f ∈ Submodule.span K ((MvPolynomial.map e ∘ v) '' (s : Set _)))
    (hd : ∀ i ∈ s, DegreeBelow d (v i))
    (hn : ∀ i ∈ s, φ ((v i).coeff i) ≠ 0)
    (hz : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (v i).coeff j = 0) :
    ∃ g : MvPolynomial (Fin 2) A, MvPolynomial.map φ g ≠ 0 ∧ DegreeBelow d g ∧
      ∀ i, VanishesTo (φ ∘ p i) (m i) (MvPolynomial.map φ g) := by
  induction s using Finset.strongInductionOn generalizing v with
  | _ s ih =>
    by_cases h : ∀ a ∈ s, ∀ i, VanishesTo (φ ∘ p i) (m i) (MvPolynomial.map φ (v a))
    · obtain ⟨a, ha⟩ : s.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hs
        simp [hf] at hs
      refine ⟨v a, ?_, hd a ha, h a ha⟩
      intro h0
      apply hn a ha
      rw [← MvPolynomial.coeff_map, h0]
      simp
    push Not at h
    obtain ⟨a, ha, i, h⟩ := h
    unfold VanishesTo at h
    push Not at h
    obtain ⟨r, t, hrt, hne⟩ := h
    rw [planeJet_map] at hne
    let l := planeJet (p i) r t
    let w (b : Fin 2 →₀ ℕ) := l (v a) • v b - l (v b) • v a
    refine ih (s.erase a) (Finset.erase_ssubset ha) w ?_ ?_ ?_ ?_
    · apply successive_span (i := a) hs (hp i r t hrt)
      · rw [Function.comp_apply, planeJet_map]
        exact fun h0 => hne (by rw [he (h0.trans (map_zero e).symm), map_zero])
      · intro b
        simp [w, l, planeJet_map, MvPolynomial.smul_eq_C_mul]
    · intro b hb u z huz
      simp [w, hd b (Finset.mem_of_mem_erase hb) u z huz,
        hd a ha u z huz]
    · intro b hb
      obtain ⟨hba, hbs⟩ := Finset.mem_erase.mp hb
      simpa [w, hz a ha b hbs hba.symm] using And.intro (show φ (l (v a)) ≠ 0 from hne)
        (hn b hbs)
    · intro b hb c hc hbc
      obtain ⟨hca, hcs⟩ := Finset.mem_erase.mp hc
      simp [w, hz a ha c hcs hca.symm,
        hz b (Finset.mem_of_mem_erase hb) c hcs hbc]

/-- Suppose points over a commutative ring admit a nonzero polynomial of strict
degree bound `d` and orders at least `m` after embedding the ring into a field.
After any ring map into an integral domain there is a nonzero polynomial over
that domain meeting the same degree and order bounds at the specialized points. -/
theorem specialize_plane_jets {e : A →+* K} (he : Function.Injective e) (φ : A →+* B)
    {d : ℕ} {p : ι → Fin 2 → A} {m : ι → ℕ} {f : MvPolynomial (Fin 2) K}
    (hf : f ≠ 0) (hd : DegreeBelow d f) (hp : ∀ i, VanishesTo (e ∘ p i) (m i) f) :
    ∃ g : MvPolynomial (Fin 2) B, g ≠ 0 ∧ DegreeBelow d g ∧
      ∀ i, VanishesTo (φ ∘ p i) (m i) g := by
  let v (a : Fin 2 →₀ ℕ) := MvPolynomial.monomial a (1 : A)
  have hs : f ∈ Submodule.span K ((MvPolynomial.map e ∘ v) '' (f.support : Set _)) := by
    conv_rhs => rw [f.as_sum]
    apply Submodule.sum_mem
    intro i hi
    have h : (MvPolynomial.map e ∘ v) i ∈ Submodule.span K
        ((MvPolynomial.map e ∘ v) '' (f.support : Set _)) :=
      Submodule.subset_span ⟨i, hi, rfl⟩
    simpa [v, MvPolynomial.smul_monomial] using Submodule.smul_mem _ (f.coeff i) h
  have hv : ∀ i ∈ f.support, DegreeBelow d (v i) := by
    intro i hi a b hab
    have hn : i ≠ planeExp a b := by
      rintro rfl
      exact MvPolynomial.mem_support_iff.mp hi (hd a b hab)
    simp [v, hn.symm]
  obtain ⟨g, hg, hg', hp'⟩ := specialize_aux he φ hf hp v hs hv (by simp [v])
    (by intro i _ j _ h; simp [v, h.symm])
  exact ⟨_, hg, hg'.map φ, hp'⟩

end MathlibExt
